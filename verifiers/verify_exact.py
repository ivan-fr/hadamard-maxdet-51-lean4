#!/usr/bin/env python3
"""Independent zero-dependency exact verifier for the n = 51 Ehlich Hadamard witness M_51.

Checks:
  1. SHA-256 checksums of witnesses/M_51.txt and witnesses/M_51_generators.json.
  2. Strict +/-1 matrix format (51 x 51).
  3. Exact Z_3 x Z_5 block-circulant generator reconstruction (179 free bits).
  4. Exact 4-block Ehlich Gram identity M_51 * M_51^T = G_Ehlich([15, 15, 15, 6]).
  5. Non-self-duality M_51^T * M_51 != M_51 * M_51^T and true Hadamard inequivalence
     of M_51 and M_51^T via the 4-way row profile on the unique 6-block.
  6. Direct exact fraction-free Bareiss integer determinant of M_51 (no Gram shortcut).
  7. Exact comparison against Caltech Oct 2026, Orrick 2019, kgrey Nov 2026, and Ehlich's s = 6 bound.
"""

from collections import Counter
from decimal import Decimal, getcontext
import hashlib
from itertools import combinations
import json
import os
import sys
import time


EXPECTED_DET = (2 ** 98) * (3 ** 29)
EXPECTED_D = (2 ** 48) * (3 ** 29)
CALTECH_OCT_2026_D = 17776121037665193653653203125
ORRICK_2019_D = 17240748636787425652496176509
KGREY_NOV22_2026_D = 19479739192299155866376989705


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def ehlich_block(i: int) -> int:
    if i < 45:
        return (i % 15) // 5
    return 3


def bareiss_det(mat: list[list[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1
    prev = 1
    for k in range(n):
        if a[k][k] == 0:
            for r in range(k + 1, n):
                if a[r][k] != 0:
                    a[k], a[r] = a[r], a[k]
                    sign = -sign
                    break
            else:
                return 0
        piv = a[k][k]
        for i in range(k + 1, n):
            aik = a[i][k]
            ai = a[i]
            ak = a[k]
            for j in range(k + 1, n):
                num = ai[j] * piv - aik * ak[j]
                assert num % prev == 0, f"Bareiss divisibility failed at ({k},{i},{j})"
                ai[j] = num // prev
        prev = piv
    return sign * a[n - 1][n - 1]


def reconstruct_from_generators(gen: dict[str, list[int]]) -> list[list[int]]:
    mat = [[0] * 51 for _ in range(51)]
    for i in range(51):
        if i < 45:
            p, a, u = i // 15, (i % 15) // 5, i % 5
        elif i == 45:
            p, a, u = 3, 0, 0
        else:
            p, a, u = 4, 0, i - 46
        for j in range(51):
            if j < 45:
                q, b, v = j // 15, (j % 15) // 5, j % 5
            elif j == 45:
                q, b, v = 3, 0, 0
            else:
                q, b, v = 4, 0, j - 46
            d = (b - a) % 3 if (p < 3 and q < 3) else 0
            vec = gen[f"B_{p}_{q}_{d}"]
            mat[i][j] = vec[0] if len(vec) == 1 else vec[(v - u) % 5]
    return mat


def main() -> int:
    t0 = time.perf_counter()
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    wdir = os.path.join(root, "witnesses")

    # 1. Verify SHA-256 manifest
    sha_path = os.path.join(wdir, "SHA256SUMS")
    with open(sha_path, "r", encoding="ascii") as f:
        entries = [line.strip().split() for line in f if line.strip()]
    assert len(entries) >= 2, "SHA256SUMS must list witness files"
    for digest, fname in entries:
        actual = sha256_file(os.path.join(wdir, fname))
        assert actual == digest, f"SHA-256 mismatch for {fname}: {actual} != {digest}"
    print(f"[OK] SHA-256 verified for {len(entries)} witness files.")

    # 2. Parse M_51.txt
    m_path = os.path.join(wdir, "M_51.txt")
    with open(m_path, "r", encoding="ascii") as f:
        lines = [line.strip() for line in f if line.strip()]
    assert len(lines) == 51, f"Expected 51 rows, got {len(lines)}"
    for idx, row in enumerate(lines):
        assert len(row) == 51, f"Row {idx} has length {len(row)}"
        assert set(row) <= {"+", "-"}, f"Row {idx} contains non-+/- chars"
    M = [[1 if ch == "+" else -1 for ch in row] for row in lines]
    print("[OK] Parsed 51 x 51 +/-1 witness matrix M_51.")

    # 3. Verify Z_3 x Z_5 generator reconstruction
    with open(os.path.join(wdir, "M_51_generators.json"), "r", encoding="ascii") as f:
        meta = json.load(f)
    gen = meta["generators"]
    free_bits = sum(len(v) for v in gen.values())
    assert free_bits == 179, f"Expected 179 generator bits, got {free_bits}"
    M_recon = reconstruct_from_generators(gen)
    assert M_recon == M, "Generator reconstruction does not match M_51.txt"
    print(f"[OK] Exact Z_3 x Z_5 generator reconstruction verified ({free_bits} bits, 0 mismatches).")

    # 4. Verify exact Ehlich 4-block Gram matrix M * M^T = G_Ehlich([15, 15, 15, 6])
    G_row = [[sum(M[i][k] * M[j][k] for k in range(51)) for j in range(51)] for i in range(51)]
    for i in range(51):
        for j in range(51):
            exp = 51 if i == j else (3 if ehlich_block(i) == ehlich_block(j) else -1)
            assert G_row[i][j] == exp, f"Gram mismatch at ({i},{j}): {G_row[i][j]} != {exp}"
    print("[OK] Exact Ehlich Gram identity M_51 * M_51^T = G_Ehlich([15, 15, 15, 6]) verified.")

    # 5. Non-self-duality and true Hadamard inequivalence of M_51 and M_51^T
    MT = [[M[j][i] for j in range(51)] for i in range(51)]
    G_col = [[sum(MT[i][k] * MT[j][k] for k in range(51)) for j in range(51)] for i in range(51)]
    assert G_col != G_row, "Expected M_51^T * M_51 != M_51 * M_51^T"

    # Unique 6-block identification via degree 5 in the |G_ij| = 3 graph
    deg_row = [sum(1 for j in range(51) if j != i and abs(G_row[i][j]) == 3) for i in range(51)]
    deg_col = [sum(1 for j in range(51) if j != i and abs(G_col[i][j]) == 3) for i in range(51)]
    blk6_row = [i for i in range(51) if deg_row[i] == 5]
    blk6_col = [i for i in range(51) if deg_col[i] == 5]
    assert blk6_row == list(range(45, 51)) and blk6_col == list(range(45, 51))
    assert set(deg_row) == {5, 14} and set(deg_col) == {5, 14}

    p4_M = Counter(
        abs(sum(M[a][c] * M[b][c] * M[d][c] * M[e][c] for c in range(51)))
        for a, b, d, e in combinations(blk6_row, 4)
    )
    p4_MT = Counter(
        abs(sum(MT[a][c] * MT[b][c] * MT[d][c] * MT[e][c] for c in range(51)))
        for a, b, d, e in combinations(blk6_col, 4)
    )
    assert p4_M == Counter({3: 15})
    assert p4_MT == Counter({3: 10, 21: 5})
    print("[OK] True Hadamard inequivalence of M_51 and M_51^T verified (6-block P_4: {3:15} vs {3:10, 21:5}).")

    # 6. Direct exact Bareiss integer determinant (no Gram shortcut)
    det_M = bareiss_det(M)
    assert det_M == EXPECTED_DET, f"det(M_51) mismatch: {det_M} != {EXPECTED_DET}"
    assert abs(det_M) == (2 ** 98) * (3 ** 29)
    assert abs(det_M) % (2 ** 50) == 0
    D_val = abs(det_M) // (2 ** 50)
    assert D_val == EXPECTED_D == 19317733870423975124426293248 == 2916 * (12 ** 23)
    print(f"[OK] Direct Bareiss exact determinant verified: det(M_51) = +2^98 * 3^29 = {det_M}")
    print(f"[OK] Normalized determinant D(M_51) = |det|/2^50 = {D_val} = 2916 * 12^23")

    # 7. Exact benchmark comparison & Ehlich s = 6 bound
    assert KGREY_NOV22_2026_D > D_val > CALTECH_OCT_2026_D > ORRICK_2019_D
    getcontext().prec = 60
    ehlich_sq_num = (48 ** 45) * (84 ** 3) * (80 ** 3) * 53
    assert ehlich_sq_num % 140 == 0
    ehlich_D = Decimal(ehlich_sq_num // 140).sqrt() / Decimal(2 ** 50)
    ratio_new = Decimal(D_val) / ehlich_D
    ratio_kgrey = Decimal(KGREY_NOV22_2026_D) / ehlich_D
    ratio_cal = Decimal(CALTECH_OCT_2026_D) / ehlich_D
    ratio_orr = Decimal(ORRICK_2019_D) / ehlich_D
    gain_cal = (Decimal(D_val) / Decimal(CALTECH_OCT_2026_D) - 1) * 100
    gain_orr = (Decimal(D_val) / Decimal(ORRICK_2019_D) - 1) * 100
    gap_kgrey = (1 - Decimal(D_val) / Decimal(KGREY_NOV22_2026_D)) * 100
    assert ratio_new > Decimal("0.953674") and ratio_new < Decimal("0.953676")

    dt = time.perf_counter() - t0
    print(f"[OK] Ehlich ratio R_E = {ratio_new:.6f} (kgrey Nov 22: {ratio_kgrey:.6f}, Caltech Oct 2026: {ratio_cal:.6f}, Orrick 2019: {ratio_orr:.6f})")
    print(f"[OK] Relative vs benchmarks: +{gain_cal:.6f}% vs Caltech Oct 2026, +{gain_orr:.6f}% vs Orrick 2019 (-{gap_kgrey:.6f}% below kgrey Nov 22)")
    print(f"ALL PYTHON EXACT CHECKS PASSED in {dt:.3f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
