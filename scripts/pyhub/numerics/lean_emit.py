"""Shared Lean 4 literal emitters and data loaders for `numerics_data/d2_*`."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Sequence


def lean_rat(r) -> str:
    """Format a rational (`sympy.Rational` or `fractions.Fraction`) as a Lean `ℚ` literal."""
    from sympy import Rational as R

    r = R(r)
    p, q = r.p, r.q
    if q == 1:
        return f"({p}:ℚ)"
    if p < 0:
        return f"(-({-p}/{q}:ℚ))"
    return f"({p}/{q}:ℚ)"


def split_rat(r) -> tuple[int, int]:
    """Return `(num, den)` with `den > 0` for a `Fraction` or `sympy.Rational`."""
    from fractions import Fraction

    fr = Fraction(r)
    return fr.numerator, fr.denominator


def lean_mat_def(name: str, M, *, ty_rows: int | None = None, ty_cols: int | None = None) -> str:
    """Emit a Lean `def <name> : Matrix (Fin r) (Fin c) ℚ := Matrix.of ![...]`."""
    n, m = M.rows, M.cols
    r = ty_rows if ty_rows is not None else n
    c = ty_cols if ty_cols is not None else m
    rows_str = []
    for i in range(n):
        row = ", ".join(lean_rat(M[i, j]) for j in range(m))
        rows_str.append(f"    ![{row}]")
    body = ",\n".join(rows_str)
    return f"def {name} : Matrix (Fin {r}) (Fin {c}) ℚ := Matrix.of ![\n{body}\n  ]"


def lean_vec_def(name: str, vec: Sequence, *, length: int | None = None) -> str:
    """Emit a Lean `def <name> : Fin n → ℚ := ![...]`."""
    n = length if length is not None else len(vec)
    elems = ", ".join(lean_rat(x) for x in vec)
    return f"def {name} : Fin {n} → ℚ := ![{elems}]"


def emit_nat_array(name: str, values: Sequence[int]) -> str:
    """Emit a Lean `def <name> : Array ℕ := #[...]`."""
    elems = ", ".join(str(v) for v in values)
    return f"def {name} : Array ℕ := #[{elems}]"


def load_head_cov_matrix(csv_path: str | Path = "numerics_data/d2_head_cov.csv"):
    """Load the exact symmetric `sympy.Matrix` from `d2_head_cov.csv`."""
    from sympy import Matrix, Rational as R

    rows = [
        [c.strip() for c in line.strip().split(", ")]
        for line in Path(csv_path).read_text(encoding="utf-8").strip().split("\n")
    ]
    n = len(rows)
    assert all(len(r) == n for r in rows), f"Matrix in {csv_path} is not square"
    S = Matrix(n, n, lambda i, j: R(rows[i][j]))
    assert S == S.T, f"Matrix in {csv_path} is not symmetric"
    return S


def load_eigenvalue_brackets(lean_path: str | Path = "numerics_data/d2_eigenvalue_brackets.lean"):
    """Parse `d2_posEigenvalueBrackets` rational pairs from the Lean file."""
    from sympy import Rational as R

    blean = Path(lean_path).read_text(encoding="utf-8")
    m = re.search(r"d2_posEigenvalueBrackets : List .*?:=\s*\[(.*?)\]", blean, re.S)
    assert m is not None, f"d2_posEigenvalueBrackets not found in {lean_path}"
    pairs = re.findall(r"\(\s*\((\d+)/(\d+)\),\s*\((\d+)/(\d+)\)\s*\)", m.group(1))
    return [(R(int(a), int(b)), R(int(c), int(d))) for (a, b, c, d) in pairs]
