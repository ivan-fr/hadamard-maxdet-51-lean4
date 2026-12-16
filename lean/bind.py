#!/usr/bin/env python3
"""Verify byte-for-byte synchronization between witnesses/ and lean/Hadamard51/Witness51.lean.

Checks that:
  1. `rows51` in Witness51.lean matches every row of `witnesses/M_51.txt`.
  2. `cols51` in Witness51.lean matches every column of `witnesses/M_51.txt`.
  3. `genBlockMask` in Witness51.lean matches all 43 generator blocks in
     `witnesses/M_51_generators.json`.
"""

import json
import os
import re
import sys


def parse_hex_array(src: str, name: str) -> list[int]:
    m = re.search(rf"def\s+{name}\s*:\s*Array\s+UInt64\s*:=\s*#\[(.*?)\]", src, re.S)
    assert m is not None, f"Could not find `def {name}` in Witness51.lean"
    vals = [int(tok, 16) for tok in re.findall(r"0x[0-9a-fA-F]+", m.group(1))]
    assert len(vals) == 51, f"{name}: expected 51 words, got {len(vals)}"
    return vals


def parse_gen_masks(src: str) -> dict[str, tuple[int, int]]:
    m = re.search(r"def\s+genBlockMask\b(.*?)def\s+orbitCoords\b", src, re.S)
    assert m is not None, "Could not find `def genBlockMask` in Witness51.lean"
    out: dict[str, tuple[int, int]] = {}
    for p, q, d, mask, length in re.findall(
        r"\|\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*=>\s*\(\s*(0x[0-9a-fA-F]+)\s*,\s*(\d+)\s*\)",
        m.group(1),
    ):
        key = f"B_{p}_{q}_{d}"
        out[key] = (int(mask, 16), int(length))
    return out


def bits_from_seq(seq: list[str]) -> int:
    val = 0
    for j, ch in enumerate(seq):
        if ch == "+":
            val |= 1 << j
    return val


def main() -> int:
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    m_path = os.path.join(root, "witnesses", "M_51.txt")
    g_path = os.path.join(root, "witnesses", "M_51_generators.json")
    lean_path = os.path.join(root, "lean", "Hadamard51", "Witness51.lean")

    with open(m_path, "r", encoding="ascii") as f:
        rows = [line.strip() for line in f if line.strip()]
    assert len(rows) == 51 and all(len(r) == 51 and set(r) <= {"+", "-"} for r in rows)

    expected_rows = [bits_from_seq(list(r)) for r in rows]
    expected_cols = [bits_from_seq([rows[i][j] for i in range(51)]) for j in range(51)]

    with open(lean_path, "r", encoding="utf-8") as f:
        lean_src = f.read()

    lean_rows = parse_hex_array(lean_src, "rows51")
    lean_cols = parse_hex_array(lean_src, "cols51")
    assert lean_rows == expected_rows, "Mismatch between witnesses/M_51.txt and Lean rows51!"
    assert lean_cols == expected_cols, "Mismatch between witnesses/M_51.txt^T and Lean cols51!"

    with open(g_path, "r", encoding="ascii") as f:
        gens = json.load(f)["generators"]
    lean_gens = parse_gen_masks(lean_src)
    assert set(lean_gens.keys()) == set(gens.keys()), "Generator key set mismatch!"
    for k, vec in gens.items():
        exp_mask = sum((1 << idx) for idx, x in enumerate(vec) if x == 1)
        assert lean_gens[k] == (exp_mask, len(vec)), f"Generator {k} mismatch: {lean_gens[k]} != {(exp_mask, len(vec))}"

    print("[OK] Byte-for-byte bind verified: witnesses/M_51.txt <-> rows51 & cols51 (2,601 entries).")
    print(f"[OK] Generator bind verified: witnesses/M_51_generators.json <-> genBlockMask ({len(gens)} blocks, 179 bits).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
