# CLAUDE.md

Claude Code entry point. Read [`AGENTS.md`](AGENTS.md) first; it is the authoritative guide.
This file records only Claude Code-specific behavior and stays short on purpose.

## Working rules

- For any multi-stage paper task, load
  [`skills/steingate-pipeline/SKILL.md`](skills/steingate-pipeline/SKILL.md). Do not reconstruct
  the pipeline from memory.
- For drafting, use `hourglass-paper-writer` for structure and claim calibration,
  `steingate-paper-drafter` for the production pipeline and STE gate, and
  `steingate-paper-format` for the LaTeX mechanics. For Lean work, use `steingate-proof-doctor` and
  `steingate-build-doctor`; before naming a lemma, query the compiled API index
  (`scripts/lean_index/query.py`, manual in `scripts/lean_index/README.md`).
- When attacking an open conjecture, theorem or formalization, start from
  [`docs/proof_pattern_playbook.md`](docs/proof_pattern_playbook.md): it maps the recurring
  proof architectures to their kernel-checked Lean basepoints and to the open targets they
  apply to.
- Trust the live `lake build` and `scripts/verify.sh`, not stale logs or copied counts.
- Only the user locks a `paper_configuration_record.md`. `STATUS: LOCKED` is ground truth.
- Do not cite unpublished self-work. Cite the author's own work only after journal or book
  publication.
- Do not commit or push without explicit permission. Do not commit generated or vendored
  directories.
- Keep this file and `AGENTS.md` lean. Prefer links over duplicated rules.

Narrower single-role agents live in `.github/agents/`.
