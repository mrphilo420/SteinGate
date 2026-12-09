#!/usr/bin/env python3
"""hourglass_scan.py — structural telemetry for a manuscript.

This is not a correctness check and not a style checker. It measures the shape
of a paper (section shares, paragraph and sentence length) and flags the named
defects from `references/diagnostics.md` that can be detected mechanically.

Everything it reports is a place to look. A flagged sentence may be correct; an
unflagged section may be hollow.

Supported inputs: LaTeX (.tex) and Markdown (.md, .markdown). Plain text is
treated as a single section.

Usage:
    python3 hourglass_scan.py manuscript.tex
    python3 hourglass_scan.py manuscript.tex --json
    python3 hourglass_scan.py manuscript.md --strict
    python3 hourglass_scan.py manuscript.tex --abstract-range 150 300

Exit status:
    0  no structural failures (warnings and infos may still be present)
    1  at least one FAIL, or any WARN/FAIL under --strict
    2  the file could not be read or parsed
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path

# --------------------------------------------------------------------------
# Findings
# --------------------------------------------------------------------------

FAIL = "FAIL"
WARN = "WARN"
INFO = "INFO"

SEVERITY_ORDER = {FAIL: 0, WARN: 1, INFO: 2}


@dataclass
class Finding:
    code: str
    severity: str
    section: str
    message: str


@dataclass
class Section:
    title: str
    body: str          # cleaned prose
    raw: str           # original text, for environment checks
    paragraphs: list[str] = field(default_factory=list)
    words: int = 0
    sentences: list[str] = field(default_factory=list)


# --------------------------------------------------------------------------
# LaTeX helpers
# --------------------------------------------------------------------------

COMMENT_RE = re.compile(r"(?<!\\)((?:\\\\)*)%.*$", re.MULTILINE)

ENV_STRIP_RE = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|eqnarray\*?|multline\*?|"
    r"displaymath|figure\*?|table\*?|tikzpicture|tabular\*?|verbatim|lstlisting|"
    r"algorithm\*?|algorithmic)\}.*?\\end\{\1\}",
    re.DOTALL,
)

DISPLAY_MATH_RE = re.compile(r"\\\[.*?\\\]|\\\(.*?\\\)", re.DOTALL)
DOUBLE_DOLLAR_RE = re.compile(r"\$\$.*?\$\$", re.DOTALL)
INLINE_DOLLAR_RE = re.compile(r"(?<!\\)\$[^$]{1,400}?\$", re.DOTALL)

CITE_RE = re.compile(r"\\cite[a-zA-Z]*\*?\s*(?:\[[^\]]*\])?\s*\{[^{}]*\}")
REF_RE = re.compile(r"\\(?:ref|eqref|autoref|cref|Cref)\s*\{[^{}]*\}")

ABBREVIATIONS = [
    "e.g.", "i.e.", "et al.", "Fig.", "Figs.", "Eq.", "Eqs.", "cf.", "vs.",
    "resp.", "approx.", "Ref.", "Refs.", "Sec.", "Secs.", "Thm.", "Lem.",
    "Cor.", "Prop.", "Def.", "Dr.", "Prof.", "St.", "No.", "vol.", "pp.",
]

SENTENCE_SPLIT_RE = re.compile(r"(?<=[.!?])\s+(?=[A-Z0-9\"“(\[])")


def strip_comments(text: str) -> str:
    return COMMENT_RE.sub(r"\1", text)


def read_group(text: str, start: int) -> tuple[str, int]:
    """Read a {...} group starting at text[start] == '{'. Returns (body, end)."""
    if start >= len(text) or text[start] != "{":
        return "", start
    depth = 0
    i = start
    while i < len(text):
        ch = text[i]
        if ch == "\\":
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start + 1 : i], i + 1
        i += 1
    return text[start + 1 :], len(text)


def find_command(text: str, name: str, pos: int = 0) -> tuple[str, int, int] | None:
    """Find \\name[opt]{arg}. Returns (arg, start, end) for the first match."""
    pattern = re.compile(r"\\" + re.escape(name) + r"\*?(?![a-zA-Z])")
    m = pattern.search(text, pos)
    if not m:
        return None
    i = m.end()
    while i < len(text) and text[i] in " \t\n":
        i += 1
    # optional [short title]
    if i < len(text) and text[i] == "[":
        depth = 0
        while i < len(text):
            if text[i] == "[":
                depth += 1
            elif text[i] == "]":
                depth -= 1
                if depth == 0:
                    i += 1
                    break
            i += 1
        while i < len(text) and text[i] in " \t\n":
            i += 1
    if i >= len(text) or text[i] != "{":
        return None
    body, end = read_group(text, i)
    return body, m.start(), end


def iter_sections_tex(text: str) -> list[tuple[int, int, str, str]]:
    """Return (level, start, title, body_span_end) in document order."""
    pattern = re.compile(r"\\(section|subsection|subsubsection)\*?(?![a-zA-Z])")
    heads: list[tuple[int, int, str, str]] = []
    for m in pattern.finditer(text):
        parsed = find_command_at(text, m.start(), m.end())
        if parsed is None:
            continue
        title, start, end = parsed
        level = {"section": 1, "subsection": 2, "subsubsection": 3}[m.group(1)]
        heads.append((level, start, end, title))
    return heads


def find_command_at(text: str, cmd_start: int, cmd_end: int) -> tuple[str, int, int] | None:
    i = cmd_end
    while i < len(text) and text[i] in " \t\n":
        i += 1
    if i < len(text) and text[i] == "[":
        depth = 0
        while i < len(text):
            if text[i] == "[":
                depth += 1
            elif text[i] == "]":
                depth -= 1
                if depth == 0:
                    i += 1
                    break
            i += 1
        while i < len(text) and text[i] in " \t\n":
            i += 1
    if i >= len(text) or text[i] != "{":
        return None
    body, end = read_group(text, i)
    return body, cmd_start, end


TITLE_BLOCKLIST = re.compile(
    r"^(abstract|summary|introduction|background|methods?|results?|discussion|"
    r"conclusions?|related work|references|acknowledg|appendix|declarations?|"
    r"preliminar|proofs?|analysis|experiments?)\b",
    re.IGNORECASE,
)


def mask_md_fences(text: str) -> str:
    """Blank fenced code while preserving character offsets."""
    out: list[str] = []
    fence: tuple[str, int] | None = None
    for line in text.split("\n"):
        m = re.match(r"^\s{0,3}(`{3,}|~{3,})(.*)$", line)
        if m:
            marker, info = m.group(1), m.group(2).strip()
            if fence is None:
                fence = (marker[0], len(marker))
                out.append(" " * len(line))
                continue
            if marker[0] == fence[0] and len(marker) >= fence[1] and not info:
                fence = None
                out.append(" " * len(line))
                continue
        out.append(" " * len(line) if fence is not None else line)
    return "\n".join(out)


def mask_tex_envs(text: str) -> str:
    """Blank verbatim-like environments while preserving offsets."""

    def repl(m: re.Match[str]) -> str:
        return re.sub(r"[^\n]", " ", m.group(0))

    return re.sub(
        r"\\begin\{(verbatim\*?|lstlisting|minted)\}.*?\\end\{\1\}",
        repl,
        text,
        flags=re.DOTALL,
    )


def iter_sections_md(text: str) -> list[tuple[int, int, str, int]]:
    heads: list[tuple[int, int, str, int]] = []
    lines = text.split("\n")
    offsets: list[int] = []
    pos = 0
    for line in lines:
        offsets.append(pos)
        pos += len(line) + 1

    for i, line in enumerate(lines):
        m = re.match(r"^(#{1,3})[ \t]+(.+?)[ \t]*#*[ \t]*$", line)
        if m:
            heads.append((len(m.group(1)), offsets[i], m.group(2).strip(), offsets[i] + len(line)))
            continue
        # Setext heading: underline directly below a nonblank text line.
        sm = re.match(r"^\s{0,3}(=+|-+)\s*$", line)
        if sm and i > 0 and lines[i - 1].strip() and not re.match(r"^\s{0,3}#", lines[i - 1]):
            if i == 1 or not lines[i - 2].strip():
                level = 1 if sm.group(1).startswith("=") else 2
                heads.append((level, offsets[i - 1], lines[i - 1].strip(), offsets[i] + len(line)))
    heads.sort(key=lambda h: h[1])
    return heads


def build_sections_tex(text: str) -> tuple[list[Section], list[Section], str]:
    masked = mask_tex_envs(text)
    heads = iter_sections_tex(masked)
    abstract = ""
    found = find_command(text, "abstract")
    if found:
        abstract, _, _ = found
    elif re.search(r"\\begin\{abstract\}", text):
        m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", text, re.DOTALL)
        if m:
            abstract = m.group(1)

    sections: list[Section] = []
    extras: list[Section] = []
    for idx, (level, start, end, title) in enumerate(heads):
        next_start = len(text)
        for level2, start2, _, _ in heads[idx + 1 :]:
            if level2 <= level:
                next_start = start2
                break
        body = text[end:next_start]
        clean_title = clean_latex(title)
        if level == 1:
            sections.append(Section(title=clean_title, body="", raw=body))
        elif level == 2 and re.search(
            r"discussion|implication|limitation|conclu|outlook", clean_title, re.IGNORECASE
        ):
            extras.append(Section(title=clean_title, body="", raw=body))
    return sections, extras, abstract


def build_sections_md(text: str) -> tuple[list[Section], list[Section], str]:
    # Drop YAML frontmatter.
    if text.startswith("---"):
        m = re.match(r"^---\n.*?\n---\n", text, re.DOTALL)
        if m:
            text = text[m.end() :]
    heads = iter_sections_md(mask_md_fences(text))

    # A single level-1 heading above level-2 headings is the document title,
    # unless it names a standard section.
    level1 = [h for h in heads if h[0] == 1]
    level2 = [h for h in heads if h[0] == 2]
    title_start = None
    if len(level1) == 1 and level2 and not TITLE_BLOCKLIST.match(level1[0][2]):
        title_start = level1[0][1]

    abstract = ""
    sections: list[Section] = []
    extras: list[Section] = []
    for idx, (level, start, title, end) in enumerate(heads):
        if level > 3:
            continue
        next_start = len(text)
        for level2_, start2, _, _ in heads[idx + 1 :]:
            if level2_ <= level:
                next_start = start2
                break
        body = text[end:next_start]
        if title.lower().strip() in {"abstract", "summary"}:
            abstract = body
            if title_start == start:
                title_start = None
            continue
        if title_start is not None and start == title_start:
            continue
        if level <= 2:
            sections.append(Section(title=title, body="", raw=body))
        elif re.search(r"discussion|implication|limitation|conclu|outlook", title, re.IGNORECASE):
            extras.append(Section(title=title, body="", raw=body))
    return sections, extras, abstract


# --------------------------------------------------------------------------
# Cleaning and counting
# --------------------------------------------------------------------------


def clean_latex(text: str) -> str:
    text = strip_comments(text)
    text = ENV_STRIP_RE.sub(" ", text)
    text = DISPLAY_MATH_RE.sub(" ", text)
    text = DOUBLE_DOLLAR_RE.sub(" ", text)
    text = INLINE_DOLLAR_RE.sub(" ", text)
    text = CITE_RE.sub("[cite]", text)
    text = REF_RE.sub("[ref]", text)
    text = re.sub(r"\\label\s*\{[^{}]*\}", " ", text)
    text = re.sub(r"\\(?:begin|end)\s*\{[^{}]*\}", " ", text)
    # Keep the argument of formatting commands, drop the command itself.
    text = re.sub(r"\\[a-zA-Z]+\*?\s*(?:\[[^\]]*\])?\s*\{([^{}]*)\}", r"\1", text)
    text = re.sub(r"\\[a-zA-Z]+\*?", " ", text)
    text = text.replace("{", " ").replace("}", " ")
    text = text.replace("~", " ").replace("\\\\", "\n\n")
    text = re.sub(r"[ \t]+", " ", text)
    return text.strip()


def clean_markdown(text: str) -> str:
    text = re.sub(r"(?ms)^```.*?^```\s*$", " ", text)
    text = re.sub(r"(?ms)^~~~.*?^~~~\s*$", " ", text)
    text = re.sub(r"(`+)(.+?)\1", " ", text)
    text = re.sub(r"!\[[^\]]*\]\([^)]*\)", " ", text)
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"^\s{0,3}(?:=+|-+)\s*$", " ", text, flags=re.MULTILINE)
    text = re.sub(r"^\s{0,3}(?:[-*+]|\d+[.)])\s+", "", text, flags=re.MULTILINE)
    text = re.sub(r"^#{1,6}\s+", "", text, flags=re.MULTILINE)
    text = re.sub(r"[*_]{1,3}([^*_]+)[*_]{1,3}", r"\1", text)
    return text.strip()


def split_paragraphs(text: str) -> list[str]:
    parts = re.split(r"\n\s*\n+", text)
    out = []
    for p in parts:
        p = " ".join(p.split())
        if len(p.split()) >= 3:
            out.append(p)
    return out


def split_sentences(paragraph: str) -> list[str]:
    protected = paragraph
    for i, abbr in enumerate(ABBREVIATIONS):
        protected = protected.replace(abbr, abbr.replace(".", f"\u0000{i}\u0000"))
    pieces = SENTENCE_SPLIT_RE.split(protected)
    restored = []
    for piece in pieces:
        for i, abbr in enumerate(ABBREVIATIONS):
            piece = piece.replace(f"\u0000{i}\u0000", ".")
        piece = piece.strip()
        if piece:
            restored.append(piece)
    return restored


def count_words(text: str) -> int:
    return len(re.findall(r"[A-Za-z0-9][A-Za-z0-9'’\-/]*", text))


def prepare(sections: list[Section], abstract: str, is_tex: bool) -> Section:
    cleaner = clean_latex if is_tex else clean_markdown
    for s in sections:
        s.body = cleaner(s.raw)
        s.paragraphs = split_paragraphs(s.body)
        s.sentences = [sent for p in s.paragraphs for sent in split_sentences(p)]
        s.words = count_words(s.body)
    abs_clean = cleaner(abstract)
    abs_paras = split_paragraphs(abs_clean)
    abs_section = Section(
        title="Abstract",
        body=abs_clean,
        raw=abstract,
        paragraphs=abs_paras,
        words=count_words(abs_clean),
    )
    abs_section.sentences = [s for p in abs_paras for s in split_sentences(p)]
    return abs_section


# --------------------------------------------------------------------------
# Section classification
# --------------------------------------------------------------------------

CORE_RE = re.compile(
    r"method|preliminar|approach|design|data|model|experiment|theory|formal|"
    r"proof|result|finding|evaluation|analysis|setting|framework|estimation|"
    r"materials|theorem|lemma|corollary|bound",
    re.IGNORECASE,
)
DISCUSSION_RE = re.compile(r"discussion|implication|limitation", re.IGNORECASE)
CONCLUSION_RE = re.compile(r"conclu|outlook|summary", re.IGNORECASE)
INTRO_RE = re.compile(r"introduction|motivation|background", re.IGNORECASE)
RELATED_RE = re.compile(r"related|literature|prior work|state of the art", re.IGNORECASE)

OVERCLAIM_WORDS = [
    r"\bnovel\b", r"\bunprecedented\b", r"\brevolutionary\b", r"\bgroundbreaking\b",
    r"\bworld-class\b", r"\bcutting-edge\b", r"\bparadigm[- ]shifting\b",
    r"\bfor the first time\b", r"\bfirst-ever\b",
    r"\bthe first (?:study|paper|method|proof|result|algorithm|to)\b",
]

# Unambiguous hype words, plus `always`; technical words such as `exact`,
# `optimal`, `complete` and `universal` are checked by the human in D10 because
# they are often correct in a mathematics title.
TITLE_STRONG_WORDS = OVERCLAIM_WORDS + [r"\balways\b"]

HEDGE_STACKS = [
    r"\bmay potentially\b", r"\bcould possibly\b", r"\bmight potentially\b",
    r"\bit is important to note\b", r"\bit should be noted\b",
    r"\bit is worth noting\b", r"\bplease note that\b",
]

GENERIC_OPENING_RE = re.compile(
    r"^\s*(in recent years|recently,|with the (rapid )?(development|advancement|growth)|"
    r"in today'?s|it is well known that|over the past (few|several) (years|decades))",
    re.IGNORECASE,
)

QUESTION_MARKERS_RE = re.compile(
    r"\?|\((?:i|ii|iii|iv|v|vi)\)|"
    r"\bwe (?:ask|address|study|investigate|report|give|present|derive|establish|prove|"
    r"show|assemble|propose|develop|introduce|test|examine)\b|"
    r"\bthis (?:paper|note|work|study) (?:asks|reports|gives|presents|derives|studies|"
    r"addresses|introduces|proposes|establishes|shows)\b|"
    r"\b(?:aim|objective|goal) of (?:this|the) (?:paper|note|work|study)\b",
    re.IGNORECASE,
)

LIMITATION_RE = re.compile(
    r"\blimitation|\bcaveat\b|\bwe do not claim\b|\bcannot be (?:ruled out|distinguished)\b|"
    r"\bthreats? to validity\b|\bwe have no proof\b|\bremains? open\b|"
    r"\bdoes not (?:assert|claim|establish|prove|derive|cover)\b|"
    r"\bdo not (?:assert|claim|establish|prove|derive|cover)\b|"
    r"\boutside (?:the|its|their) (?:present |current )?scope\b|"
    r"\bnot (?:intended|designed) to\b|\bshould not be read as\b|"
    r"\bnot a (?:rate|proof|claim) theorem\b",
    re.IGNORECASE,
)

SIGNIFICANCE_RE = re.compile(r"\bsignificant(ly)?\b", re.IGNORECASE)
QUANT_RE = re.compile(r"\d|\bp\s*[<=>]|\bCI\b|confidence interval|\beffect size\b", re.IGNORECASE)


def find_section(sections: list[Section], pattern: re.Pattern) -> Section | None:
    for s in sections:
        if pattern.search(s.title):
            return s
    return None


def snippet(text: str, limit: int = 90) -> str:
    text = " ".join(text.split())
    return text if len(text) <= limit else text[: limit - 1].rstrip() + "…"


# --------------------------------------------------------------------------
# Checks
# --------------------------------------------------------------------------


def run_checks(
    sections: list[Section],
    extras: list[Section],
    abstract: Section,
    title: str,
    abstract_range: tuple[int, int],
) -> list[Finding]:
    findings: list[Finding] = []
    total_words = sum(s.words for s in sections) or 1
    search = sections + extras

    intro = find_section(search, INTRO_RE)
    disc = find_section(search, DISCUSSION_RE)
    concl = find_section(search, CONCLUSION_RE)
    core = [s for s in sections if CORE_RE.search(s.title)]

    def add(code: str, sev: str, section: str, message: str) -> None:
        findings.append(Finding(code, sev, section, message))

    # --- Abstract ---------------------------------------------------------
    if abstract.words == 0:
        severity = FAIL if total_words > 500 else (WARN if total_words > 150 else INFO)
        add(
            "ABSTRACT_MISSING",
            severity,
            "Abstract",
            "No abstract found (or it could not be parsed).",
        )
    else:
        lo, hi = abstract_range
        if not (lo <= abstract.words <= hi):
            add(
                "ABSTRACT_LENGTH",
                WARN,
                "Abstract",
                f"{abstract.words} words, outside the {lo}–{hi} range. "
                "Confirm the venue limit before cutting.",
            )

    # --- Shape ------------------------------------------------------------
    if not core:
        core = [
            s
            for s in sections
            if re.search(r"\\begin\{(theorem|proposition|lemma|corollary)\}", s.raw)
        ]
    if not core and total_words > 1500:
        add(
            "SHAPE_NO_CORE",
            FAIL if total_words > 2500 else WARN,
            "—",
            "No narrow-core section identified from headings or formal content "
            "(Methods, Preliminaries, Results, Proofs, Model, Evaluation). Check "
            "that the hourglass has a waist before editing prose.",
        )
    if not disc and total_words > 2500:
        if concl:
            add(
                "SHAPE_DISCUSSION_FOLDED",
                INFO,
                concl.title,
                "No separate Discussion section; the Conclusion carries the outward "
                "half. Check that it widens before it closes the loop.",
            )
        else:
            add(
                "SHAPE_NO_DISCUSSION",
                WARN,
                "—",
                "No Discussion and no Conclusion in a manuscript over 2500 words. "
                "The outward half of the hourglass is missing.",
            )
    if not concl and total_words > 2500:
        add("SHAPE_NO_CONCLUSION", INFO, "—", "No Conclusion section found.")

    if intro and intro.words > 0:
        if not QUESTION_MARKERS_RE.search(intro.body):
            add(
                "SHAPE_NO_QUESTION",
                WARN,
                intro.title,
                "No explicit question, numbered objective, or 'we ask' statement "
                "in the Introduction. The funnel has no exit.",
            )
        first_sentence = intro.sentences[0] if intro.sentences else ""
        if first_sentence and GENERIC_OPENING_RE.search(first_sentence):
            add(
                "GENERIC_OPENING",
                WARN,
                intro.title,
                f"Opening is true of many papers and carries no information: "
                f"'{snippet(first_sentence)}'",
            )

    if intro and disc and intro.words > 0:
        ratio = disc.words / intro.words
        if ratio < 0.5:
            add(
                "SHAPE_DISCUSSION_THIN",
                WARN,
                disc.title,
                f"Discussion is {disc.words} words against an Introduction of "
                f"{intro.words} ({ratio:.2f}×). The outward half is thinner than "
                "the inward half.",
            )

    # --- Waist discipline --------------------------------------------------
    if disc:
        if re.search(r"\\begin\{(theorem|lemma|definition|proposition|corollary)\}", disc.raw):
            add(
                "DISCUSSION_NEW_FORMAL",
                WARN,
                disc.title,
                "A theorem-like environment appears in the Discussion. If it is a "
                "restatement or a status ledger, say so explicitly; if it is new "
                "formal content, move it to Results or an appendix.",
            )
        if re.search(
            r"\b(?:we|here|we now|we then)\b[^.]{0,30}\b(?:prove|derive|establish)\b",
            disc.body,
            re.IGNORECASE,
        ):
            add(
                "RESULTS_RE_RUN",
                WARN,
                disc.title,
                "The Discussion contains proof verbs ('we prove/derive/establish'). "
                "Interpret the result instead of re-deriving it.",
            )
        if not LIMITATION_RE.search(disc.title + " " + disc.body):
            add(
                "LIMITATIONS_MISSING",
                WARN,
                disc.title,
                "No limitations paragraph detected. State what the design or proof "
                "cannot establish, and the direction of the likely bias.",
            )

    if concl and concl is not disc:
        if re.search(r"\\cite", concl.raw):
            add(
                "CONCLUSION_NEW_CITATION",
                INFO,
                concl.title,
                "The Conclusion cites sources. Most venues expect no new literature here.",
            )

    # --- Claim language ----------------------------------------------------
    claim_sections = [abstract] + [s for s in (intro, disc, concl) if s is not None]
    seen_terms: set[tuple[str, str]] = set()
    for s in claim_sections:
        if s.words == 0:
            continue
        low = s.body
        for pat in OVERCLAIM_WORDS:
            for m in re.finditer(pat, low, re.IGNORECASE):
                key = (s.title, m.group(0).lower())
                if key in seen_terms:
                    continue
                seen_terms.add(key)
                add(
                    "OVERCLAIM_WORD",
                    WARN,
                    s.title,
                    f"'{m.group(0)}' is a claim, not a modifier: "
                    f"'{snippet(low[max(0, m.start() - 50) : m.end() + 50])}'",
                )
        for pat in HEDGE_STACKS:
            for m in re.finditer(pat, low, re.IGNORECASE):
                add(
                    "HEDGE_STACK",
                    INFO,
                    s.title,
                    f"Stacked hedge: '{snippet(low[max(0, m.start() - 40) : m.end() + 40])}'",
                )
        for m in SIGNIFICANCE_RE.finditer(low):
            window = low[max(0, m.start() - 60) : m.end() + 60]
            if not QUANT_RE.search(window):
                add(
                    "UNQUANTIFIED_SIGNIFICANCE",
                    WARN,
                    s.title,
                    f"'significant' with no test or estimate nearby: '{snippet(window)}'",
                )

    # --- Title -------------------------------------------------------------
    if title:
        for pat in TITLE_STRONG_WORDS:
            m = re.search(pat, title, re.IGNORECASE)
            if not m:
                continue
            in_abstract = bool(re.search(pat, abstract.body, re.IGNORECASE))
            note = (
                "The abstract repeats the word, so both need the same support."
                if in_abstract
                else "The abstract does not use the word, so the title asserts more than the paper."
            )
            add(
                "TITLE_OVERCLAIM",
                WARN,
                "Title",
                f"'{m.group(0)}' is a claim, not a modifier. {note}",
            )

    # --- Paragraph and sentence length ------------------------------------
    for s in [abstract] + sections:
        for p in s.paragraphs:
            sents = split_sentences(p)
            if s.title != "Abstract" and len(sents) > 6:
                add(
                    "LONG_PARAGRAPH",
                    INFO,
                    s.title,
                    f"{len(sents)} sentences; opens '{snippet(p, 70)}'",
                )
        long_sents = [(count_words(x), x) for x in s.sentences if count_words(x) > 45]
        for n, x in sorted(long_sents, reverse=True)[:3]:
            add("LONG_SENTENCE", INFO, s.title, f"{n} words: '{snippet(x)}'")

    # --- Empty sections ----------------------------------------------------
    for s in sections:
        if CONCLUSION_RE.search(s.title) or re.search(
            r"declaration|acknowledg|statement|supplement|funding|data availability|"
            r"credit|conflict|ethic|reproduc",
            s.title,
            re.IGNORECASE,
        ):
            continue
        if s.words and s.words < 40:
            add("EMPTY_SECTION", WARN, s.title, f"Only {s.words} words. Is this section needed?")

    return findings


# --------------------------------------------------------------------------
# Report
# --------------------------------------------------------------------------


def guess_archetype(sections: list[Section], title: str) -> str:
    body = " ".join(s.body for s in sections).lower()
    titles = " ".join(s.title.lower() for s in sections)
    if re.search(r"\blean\s*4\b|\bmathlib\b|\bformaliz|\baxiom\b|#print axioms|sorryAx", body) or re.search(
        r"formaliz|proof assistant|lean\s*4", titles
    ):
        return "formalization"
    if re.search(r"theorem|lemma|proof|proposition", body) and re.search(
        r"preliminar|proof|result", titles
    ):
        return "theoretical / mathematical"
    if re.search(r"dataset|baseline|ablation|epoch|hyperparameter|f1|accuracy", body):
        return "computational / ML"
    if re.search(r"participant|interview|questionnaire|survey|respondent", body):
        return "empirical"
    if re.search(r"theme|coding|qualitative|grounded theory", body):
        return "qualitative"
    return "empirical (default)"


def build_report(
    path: Path,
    sections: list[Section],
    abstract: Section,
    title: str,
    findings: list[Finding],
) -> dict:
    total = sum(s.words for s in sections) + abstract.words or 1
    rows = []
    for s in [abstract] + sections:
        mean_sent = (
            sum(count_words(x) for x in s.sentences) / len(s.sentences) if s.sentences else 0.0
        )
        max_sent = max((count_words(x) for x in s.sentences), default=0)
        rows.append(
            {
                "title": s.title,
                "words": s.words,
                "share": round(100.0 * s.words / total, 1),
                "paragraphs": len(s.paragraphs),
                "sentences": len(s.sentences),
                "mean_sentence_words": round(mean_sent, 1),
                "max_sentence_words": max_sent,
            }
        )
    counts = {FAIL: 0, WARN: 0, INFO: 0}
    for f in findings:
        counts[f.severity] = counts.get(f.severity, 0) + 1
    return {
        "file": str(path),
        "title": title,
        "archetype_guess": guess_archetype(sections, title),
        "total_words": total,
        "sections": rows,
        "findings": [
            {
                "code": f.code,
                "severity": f.severity,
                "section": f.section,
                "message": f.message,
            }
            for f in sorted(findings, key=lambda x: (SEVERITY_ORDER[x.severity], x.code))
        ],
        "counts": counts,
    }


def print_report(report: dict) -> None:
    print(f"hourglass_scan — {report['file']}")
    print(f"title: {report['title'] or '(not found)'}")
    print(f"archetype guess: {report['archetype_guess']}   words: {report['total_words']}")
    print()
    header = f"{'section':38} {'words':>6} {'share':>6} {'¶':>4} {'sent':>5} {'avg':>5} {'max':>5}"
    print(header)
    print("-" * len(header))
    for row in report["sections"]:
        name = row["title"][:38]
        print(
            f"{name:38} {row['words']:6d} {row['share']:5.1f}% "
            f"{row['paragraphs']:4d} {row['sentences']:5d} "
            f"{row['mean_sentence_words']:5.1f} {row['max_sentence_words']:5d}"
        )
    print()
    if not report["findings"]:
        print("[OK] No mechanical findings. Structural judgement is still yours.")
        return
    for f in report["findings"]:
        print(f"{f['severity']:4} {f['code']:26} {f['section']}: {f['message']}")
    c = report["counts"]
    print()
    print(f"summary: {c[FAIL]} fail, {c[WARN]} warn, {c[INFO]} info")


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------


def md_title(text: str) -> str:
    if text.startswith("---"):
        m = re.match(r"^---\n(.*?)\n---", text, re.DOTALL)
        if m:
            t = re.search(r"^title:\s*(.+)$", m.group(1), re.MULTILINE)
            if t:
                return t.group(1).strip().strip("\"'")
    masked = mask_md_fences(text)
    for level, _start, heading, _end in iter_sections_md(masked):
        if level == 1 and not TITLE_BLOCKLIST.match(heading):
            return heading
    return ""


def load(path: Path) -> tuple[list[Section], list[Section], Section, str, bool]:
    text = path.read_text(errors="ignore")
    is_tex = path.suffix.lower() == ".tex"
    if is_tex:
        body = strip_comments(text)
        sections, extras, abstract_raw = build_sections_tex(body)
        title = ""
        found = find_command(body, "title")
        if found:
            title = clean_latex(found[0])
    elif path.suffix.lower() in {".md", ".markdown"}:
        sections, extras, abstract_raw = build_sections_md(text)
        title = md_title(text)
        if not sections and not extras and not abstract_raw.strip():
            body_only = re.sub(r"^---\n.*?\n---\n", "", text, flags=re.DOTALL)
            sections = [Section(title="(body)", body="", raw=body_only)]
        is_tex = False
    else:
        sections = []
        extras = []
        abstract_raw = ""
        title = ""
        is_tex = False
        # Plain text: one section.
        sections.append(Section(title="(body)", body="", raw=text))

    abstract = prepare(sections + extras, abstract_raw, is_tex)
    return sections, extras, abstract, title, is_tex


def main() -> None:
    ap = argparse.ArgumentParser(description="Structural telemetry for a manuscript.")
    ap.add_argument("path", help="LaTeX (.tex) or Markdown (.md) manuscript")
    ap.add_argument("--json", action="store_true", help="Emit JSON instead of text")
    ap.add_argument("--strict", action="store_true", help="Exit 1 on any warning or failure")
    ap.add_argument(
        "--abstract-range",
        nargs=2,
        type=int,
        default=[120, 350],
        metavar=("MIN", "MAX"),
        help="Accepted abstract word range (default: 120 350)",
    )
    args = ap.parse_args()

    path = Path(args.path)
    if not path.exists():
        print(f"error: file not found: {path}", file=sys.stderr)
        raise SystemExit(2)
    try:
        sections, extras, abstract, title, is_tex = load(path)
    except Exception as exc:  # noqa: BLE001 - report and exit 2
        print(f"error: could not parse {path}: {exc}", file=sys.stderr)
        raise SystemExit(2)

    if not sections and abstract.words == 0:
        print(f"error: no sections found in {path}", file=sys.stderr)
        raise SystemExit(2)

    findings = run_checks(
        sections, extras, abstract, title, (args.abstract_range[0], args.abstract_range[1])
    )
    report = build_report(path, sections, abstract, title, findings)

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print_report(report)

    has_fail = any(f.severity == FAIL for f in findings)
    has_warn = any(f.severity == WARN for f in findings)
    if has_fail or (args.strict and has_warn):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
