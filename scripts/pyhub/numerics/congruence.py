"""Exact rational congruence diagonalization and inertia counting."""

from __future__ import annotations


def congruence_diagonalize(M):
    """Return `(B, Binv, D)` with `M = B^T * diag(D) * B` and `B * Binv = Binv * B = I`.

    General rational congruence; handles zero pivots via the 2x2 hyperbolic block
    `[[1, 1], [1, -1]]`.
    """
    from sympy import Matrix, Rational as R, eye

    n = M.rows
    A = M.copy()
    B = eye(n)
    k = 0
    while k < n:
        if A[k, k] != 0:
            a = A[k, k]
            E = eye(n)
            Ein = eye(n)
            for j in range(k + 1, n):
                if A[j, k] != 0:
                    f = A[j, k] / a
                    E[j, k] = -f
                    Ein[j, k] = f
            A = E * A * E.T
            B = Ein.T * B
            k += 1
        else:
            jp = None
            for j in range(k + 1, n):
                if A[k, j] != 0:
                    jp = j
                    break
            if jp is None:
                k += 1
                continue
            E = eye(n)
            E[k, k] = 1
            E[k, jp] = 1
            E[jp, k] = 1
            E[jp, jp] = -1
            Ein = eye(n)
            Ein[k, k] = R(1, 2)
            Ein[k, jp] = R(1, 2)
            Ein[jp, k] = R(1, 2)
            Ein[jp, jp] = R(-1, 2)
            A = E * A * E.T
            B = Ein.T * B
    D = [A[i, i] for i in range(n)]
    Binv = B.inv()
    diagM = Matrix(n, n, lambda i, j: D[i] if i == j else 0)
    assert B.T * diagM * B == M, "congruence check FAILED (M != B^T D B)"
    assert B * Binv == eye(n) and Binv * B == eye(n), "B invertibility FAILED"
    return B, Binv, D


def sign_counts(D) -> tuple[int, int, int]:
    """Return `(pos, neg, zero)` counts of diagonal entries."""
    pos = sum(1 for d in D if d > 0)
    neg = sum(1 for d in D if d < 0)
    zero = sum(1 for d in D if d == 0)
    return pos, neg, zero
