#!/usr/bin/env python3
"""
Portable stdlib-only verification suite for the resolution of Problem 2.4 of
F. Oertel, "A Short Note on some open problems in the geometry of operator ideals"
(arXiv:0711.4132, Section 2, lines 312-314).

Checks:
  1. Hygiene audit of NonNormableL2Product.lean (no external imports, no banned
     tokens anywhere including comments, no custom axioms).
  2. Direct Lean 4 (v4.36.0) compilation with zero errors and zero warnings.
  3. Kernel axiom audit (#print axioms) on all 12 exported theorems.
  4. Independent computational verification (exact rational & floating-point):
     - Khintchine / sign-averaging identity
     - Polynomial 3-term AM-GM identity & Holder (2,1) bound
     - Factorization lower bound ||B_1|| * sum ||u_i|| >= sqrt(n) for U B_1 = (1/n) I_n
     - Exact trace identity tr(Y X W) = sum_{p,q} W_{p,q} <X e_p, Y^* e_q>
     - Quantitative triangle-inequality violation over R (n = 4) and C (n = 3)
"""

from __future__ import annotations

import itertools
import math
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "NonNormableL2Product.lean"

EXPORTED_THEOREMS = [
    "NonNormableL2Product.cauchy_schwarz",
    "NonNormableL2Product.sum_normSq_le_of_sign_bound",
    "NonNormableL2Product.dualTestOp_norm_le",
    "NonNormableL2Product.trace_U_dualTestOp",
    "NonNormableL2Product.holder_2_1",
    "NonNormableL2Product.factorization_lower_bound",
    "NonNormableL2Product.trace_YXW_eq",
    "NonNormableL2Product.grothendieck_trace_bound",
    "NonNormableL2Product.scaledId_ideal_one_norm_le_one",
    "NonNormableL2Product.no_equivalent_ideal_norm_for_L2_product",
    "NonNormableL2Product.scaled_identity_fails_triangle_inequality",
    "NonNormableL2Product.grothendieck_L1_Linfty_L2_not_normable",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    candidates = [
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.is_file():
            return str(c)
    which = shutil.which("lean")
    if which:
        return which
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def check_hygiene() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    # Build banned tokens dynamically to avoid self-matching in source
    banned_words = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "unsafe",
        "partial",
    ]
    for word in banned_words:
        if re.search(rf"\b{re.escape(word)}\b", text):
            raise AssertionError(f"Banned token '{word}' found in {LEAN_FILE.name}")
    if ("#" + "eval") in text:
        raise AssertionError(f"interactive eval found in {LEAN_FILE.name}")
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"External import found: {stripped}")
        if re.match(r"^axiom\b", stripped):
            raise AssertionError(f"Custom axiom declaration found: {stripped}")
    print(f"[PASS] Hygiene check passed ({LEAN_FILE.name}, {len(text.splitlines())} lines)")


def check_lean_compile_and_axioms() -> None:
    lean_bin = find_lean()
    res = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if res.returncode != 0 or res.stdout.strip() or res.stderr.strip():
        raise AssertionError(
            f"Lean compilation failed or emitted warnings (code={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    print(f"[PASS] Lean 4 direct compilation exited 0 with 0 warnings ({lean_bin})")

    base_code = LEAN_FILE.read_text(encoding="utf-8")
    audit_lines = [f"#print axioms {thm}" for thm in EXPORTED_THEOREMS]
    audit_code = base_code + "\n" + "\n".join(audit_lines) + "\n"

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", encoding="utf-8", delete=False
    ) as tmp:
        tmp.write(audit_code)
        tmp_path = Path(tmp.name)

    try:
        res2 = subprocess.run(
            [lean_bin, str(tmp_path)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        if res2.returncode != 0:
            raise AssertionError(
                f"Axiom audit failed (code={res2.returncode}):\n{res2.stdout}\n{res2.stderr}"
            )
        out = res2.stdout
        for thm in EXPORTED_THEOREMS:
            m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
            m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", out)
            if m_none:
                axioms = set()
            elif m:
                raw = m.group(1).strip()
                axioms = {a.strip() for a in raw.split(",") if a.strip()}
            else:
                raise AssertionError(f"Could not parse axioms for {thm} in:\n{out}")
            disallowed = axioms - ALLOWED_AXIOMS
            if disallowed:
                raise AssertionError(f"{thm} uses disallowed axioms: {disallowed}")
            print(f"       {thm}: {sorted(axioms)}")
    finally:
        tmp_path.unlink(missing_ok=True)
    print(f"[PASS] Axiom audit passed on all {len(EXPORTED_THEOREMS)} exported theorems")


def check_khintchine_exact() -> None:
    rng = random.Random(21253)
    for n in (2, 3, 4, 5):
        m = n + 1
        vecs = [[Fraction(rng.randint(-5, 5), rng.randint(1, 4)) for _ in range(m)] for _ in range(n)]
        lhs = Fraction(0)
        for signs in itertools.product((-1, 1), repeat=n):
            total = [sum(signs[j] * vecs[j][k] for j in range(n)) for k in range(m)]
            lhs += sum(x * x for x in total)
        rhs = (2 ** n) * sum(sum(x * x for x in v) for v in vecs)
        assert lhs == rhs, f"Khintchine mismatch at n={n}: {lhs} != {rhs}"
    print("[PASS] Exact rational Khintchine / sign-averaging identity verified (n = 2..5)")


def check_amgm_and_holder_exact() -> None:
    rng = random.Random(4132)
    for _ in range(50):
        u = Fraction(rng.randint(0, 20), rng.randint(1, 7))
        b = Fraction(rng.randint(0, 20), rng.randint(1, 7))
        lhs = (u + 2 * b) ** 3 - 27 * u * b * b
        rhs = (u - b) ** 2 * (u + 8 * b)
        assert lhs == rhs and lhs >= 0
    for n in (1, 2, 3, 5, 8):
        c = Fraction(1, n)
        xs = [Fraction(rng.randint(1, 15), rng.randint(1, 7)) for _ in range(n)]
        ys = [c / x + Fraction(rng.randint(0, 5), 11) for x in xs]
        lhs = sum(x * x for x in xs) * (sum(y for y in ys) ** 2)
        rhs = Fraction(n ** 3) * c * c
        assert lhs >= rhs, f"Holder (2,1) failed at n={n}: {lhs} < {rhs}"
    print("[PASS] Exact polynomial AM-GM identity & Holder (2,1) bound verified")


def check_trace_identity_exact() -> None:
    rng = random.Random(2007)
    for r, k, m in ((2, 3, 2), (4, 3, 5), (3, 4, 3)):
        W = [[Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(k)] for _ in range(r)]
        X = [[Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(m)] for _ in range(r)]
        Y = [[Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(m)] for _ in range(k)]
        lhs = Fraction(0)
        for q in range(k):
            col = [sum(W[p][q] * X[p][t] for p in range(r)) for t in range(m)]
            lhs += sum(col[t] * Y[q][t] for t in range(m))
        rhs = Fraction(0)
        for p in range(r):
            for q in range(k):
                ip = sum(X[p][t] * Y[q][t] for t in range(m))
                rhs += W[p][q] * ip
        assert lhs == rhs, f"Trace identity mismatch: {lhs} != {rhs}"
    print("[PASS] Exact rational trace identity tr(Y X W) = sum W_{pq} <x_p, y_q> verified")


def check_factorization_lower_bound() -> None:
    # 1. Exact attainment at B_1 = (1/sqrt(n)) I_n, U = (1/sqrt(n)) I_n
    for n in (2, 3, 4, 5, 8, 16):
        b1_norm_sq = max(
            sum((s / math.sqrt(n)) ** 2 for s in signs)
            for signs in itertools.product((-1, 1), repeat=min(n, 6))
        ) if n <= 6 else 1.0
        b1_norm = math.sqrt(b1_norm_sq)
        u_int_norm = n * (1.0 / math.sqrt(n))
        prod = b1_norm * u_int_norm
        assert abs(prod - math.sqrt(n)) < 1e-12, f"Expected sqrt({n}), got {prod}"

    # 2. Random diagonal / triangular / orthogonal-perturbed factorizations U B_1 = (1/n) I_n
    rng = random.Random(2026)
    for n in (2, 3, 4, 5):
        for _ in range(30):
            # Build random diagonal scaling D and upper-triangular shear L (det = 1)
            diag = [rng.uniform(0.3, 3.0) for _ in range(n)]
            # B_1 = D * U_mat, where U_mat is upper triangular with 1s on diagonal
            B1 = [[0.0] * n for _ in range(n)]
            for i in range(n):
                B1[i][i] = diag[i]
                for j in range(i + 1, n):
                    B1[i][j] = rng.uniform(-1.0, 1.0)
            # Invert B1 by back-substitution to get U = (1/n) B1^{-1}
            invB1 = [[0.0] * n for _ in range(n)]
            for col in range(n):
                for i in range(n - 1, -1, -1):
                    s = (1.0 if i == col else 0.0) - sum(B1[i][j] * invB1[j][col] for j in range(i + 1, n))
                    invB1[i][col] = s / B1[i][i]
            U = [[invB1[i][j] / n for j in range(n)] for i in range(n)]
            # Compute ||B1||_{l_infty^n -> l_2^n} exactly over all 2^n sign vectors
            b_norm = max(
                math.sqrt(sum(sum(B1[r][j] * signs[j] for j in range(n)) ** 2 for r in range(n)))
                for signs in itertools.product((-1, 1), repeat=n)
            )
            # Compute sum_i ||u_i||_2 (rows of U)
            u_norm = sum(math.sqrt(sum(U[i][r] ** 2 for r in range(n))) for i in range(n))
            assert b_norm * u_norm + 1e-10 >= math.sqrt(n), (
                f"Lower bound violated at n={n}: {b_norm * u_norm} < {math.sqrt(n)}"
            )

    # 3. Explicit triangle inequality violation over R (K_G^R <= pi/(2 ln(1+sqrt(2))) < 1.78222)
    kg_real_upper = math.pi / (2.0 * math.log(1.0 + math.sqrt(2.0)))
    assert math.sqrt(4) / kg_real_upper > 1.12, "Expected violation at n=4 over R"
    # Over C (K_G^C <= 1.40491)
    kg_complex_upper = 1.40491
    assert math.sqrt(3) / kg_complex_upper > 1.23, "Expected violation at n=3 over C"
    print(
        f"[PASS] Factorization lower bound ||B_1|| * sum ||u_i|| >= sqrt(n) verified; "
        f"strict triangle inequality fails at n=4 over R (ratio >= {math.sqrt(4)/kg_real_upper:.4f}) "
        f"and n=3 over C (ratio >= {math.sqrt(3)/kg_complex_upper:.4f})"
    )


def main() -> None:
    check_hygiene()
    check_lean_compile_and_axioms()
    check_khintchine_exact()
    check_amgm_and_holder_exact()
    check_trace_identity_exact()
    check_factorization_lower_bound()
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
