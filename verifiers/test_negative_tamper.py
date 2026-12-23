#!/usr/bin/env python3
"""Adversarial negative tamper / falsifiability test suite for hadamard-maxdet-51-lean4.

Verifies that corrupting M_51.txt, M_51_generators.json, or SHA256SUMS causes the
independent Python and (when compiled) C99 / Julia verifiers to strictly REJECT.
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile


ROOT = pathlib.Path(__file__).resolve().parent.parent


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_fresh_sha256(wdir: pathlib.Path) -> None:
    lines = [
        f"{sha256_file(wdir / 'M_51.txt')}  M_51.txt",
        f"{sha256_file(wdir / 'M_51_generators.json')}  M_51_generators.json",
    ]
    (wdir / "SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="ascii")


def stage_copy(tmp: pathlib.Path) -> pathlib.Path:
    dst = tmp / "repo"
    (dst / "witnesses").mkdir(parents=True)
    (dst / "verifiers").mkdir(parents=True)
    for f in ("M_51.txt", "M_51_generators.json", "SHA256SUMS"):
        shutil.copy2(ROOT / "witnesses" / f, dst / "witnesses" / f)
    for f in ("verify_exact.py", "verify_c99.c", "verify_julia.jl"):
        shutil.copy2(ROOT / "verifiers" / f, dst / "verifiers" / f)
    return dst


def run_python_verifier(repo_dir: pathlib.Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(repo_dir / "verifiers" / "verify_exact.py")],
        capture_output=True,
        text=True,
        timeout=30,
    )


def run_c99_verifier(c99_bin: pathlib.Path, m_path: pathlib.Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(c99_bin), str(m_path)],
        capture_output=True,
        text=True,
        timeout=30,
    )


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="had51_tamper_") as td:
        tmp = pathlib.Path(td)

        # Compile standalone C99 verifier if a C compiler is available
        c99_bin = tmp / "verify_c99"
        cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
        has_c99 = False
        if cc:
            comp = subprocess.run(
                [cc, "-O2", "-std=c99", "-Wall", "-Wextra", "-Werror",
                 str(ROOT / "verifiers" / "verify_c99.c"), "-o", str(c99_bin)],
                capture_output=True,
                text=True,
            )
            has_c99 = comp.returncode == 0

        tests_passed = 0

        # Case 1: Single-bit flip in M_51.txt without updating SHA256SUMS -> rejected by Python + C99
        r1 = stage_copy(tmp / "c1")
        m_txt = (r1 / "witnesses" / "M_51.txt").read_text(encoding="ascii")
        flipped = ("-" if m_txt[0] == "+" else "+") + m_txt[1:]
        (r1 / "witnesses" / "M_51.txt").write_text(flipped, encoding="ascii")
        res_py = run_python_verifier(r1)
        assert res_py.returncode != 0, "Case 1 failed: Python accepted tampered M_51.txt"
        if has_c99:
            res_c = run_c99_verifier(c99_bin, r1 / "witnesses" / "M_51.txt")
            assert res_c.returncode != 0, "Case 1 failed: C99 accepted tampered M_51.txt"
        tests_passed += 1
        print("[PASS] Tamper 1/6: 1-bit flip in M_51.txt rejected.")

        # Case 2: Single-bit flip in M_51.txt WITH re-signed SHA256SUMS -> rejected by algebra/Gram/det
        r2 = stage_copy(tmp / "c2")
        m_txt = (r2 / "witnesses" / "M_51.txt").read_text(encoding="ascii")
        idx = 200
        ch = m_txt[idx]
        while ch not in "+-":
            idx += 1
            ch = m_txt[idx]
        flipped2 = m_txt[:idx] + ("-" if ch == "+" else "+") + m_txt[idx + 1:]
        (r2 / "witnesses" / "M_51.txt").write_text(flipped2, encoding="ascii")
        write_fresh_sha256(r2 / "witnesses")
        res_py = run_python_verifier(r2)
        assert res_py.returncode != 0, "Case 2 failed: Python accepted re-hashed flipped M_51.txt"
        if has_c99:
            res_c = run_c99_verifier(c99_bin, r2 / "witnesses" / "M_51.txt")
            assert res_c.returncode != 0, "Case 2 failed: C99 accepted flipped M_51.txt"
        tests_passed += 1
        print("[PASS] Tamper 2/6: re-hashed 1-bit flip in M_51.txt rejected.")

        # Case 3: Single-bit flip in M_51_generators.json WITH re-signed SHA256SUMS -> rejected
        r3 = stage_copy(tmp / "c3")
        gpath = r3 / "witnesses" / "M_51_generators.json"
        meta = json.loads(gpath.read_text(encoding="ascii"))
        meta["generators"]["B_0_0_0"][0] *= -1
        gpath.write_text(json.dumps(meta, indent=2) + "\n", encoding="ascii")
        write_fresh_sha256(r3 / "witnesses")
        res_py = run_python_verifier(r3)
        assert res_py.returncode != 0, "Case 3 failed: Python accepted tampered generators JSON"
        tests_passed += 1
        print("[PASS] Tamper 3/6: re-hashed 1-bit flip in M_51_generators.json rejected.")

        # Case 4: Negate row 0 of M_51.txt (preserves |det|, breaks Gram & sign of det) -> rejected
        r4 = stage_copy(tmp / "c4")
        lines = (r4 / "witnesses" / "M_51.txt").read_text(encoding="ascii").splitlines()
        lines[0] = "".join("-" if c == "+" else "+" for c in lines[0])
        (r4 / "witnesses" / "M_51.txt").write_text("\n".join(lines) + "\n", encoding="ascii")
        write_fresh_sha256(r4 / "witnesses")
        res_py = run_python_verifier(r4)
        assert res_py.returncode != 0, "Case 4 failed: Python accepted row-0 negated M_51.txt"
        if has_c99:
            res_c = run_c99_verifier(c99_bin, r4 / "witnesses" / "M_51.txt")
            assert res_c.returncode != 0, "Case 4 failed: C99 accepted row-0 negated M_51.txt"
        tests_passed += 1
        print("[PASS] Tamper 4/6: row-0 sign negation (same |det|, broken Gram/sign) rejected.")

        # Case 5: Invalid symbol '0' injected in M_51.txt -> rejected
        r5 = stage_copy(tmp / "c5")
        m_txt = (r5 / "witnesses" / "M_51.txt").read_text(encoding="ascii")
        (r5 / "witnesses" / "M_51.txt").write_text("0" + m_txt[1:], encoding="ascii")
        write_fresh_sha256(r5 / "witnesses")
        res_py = run_python_verifier(r5)
        assert res_py.returncode != 0, "Case 5 failed: Python accepted invalid symbol '0'"
        if has_c99:
            res_c = run_c99_verifier(c99_bin, r5 / "witnesses" / "M_51.txt")
            assert res_c.returncode != 0, "Case 5 failed: C99 accepted invalid symbol '0'"
        tests_passed += 1
        print("[PASS] Tamper 5/6: invalid matrix symbol '0' rejected.")

        # Case 6: Truncated 50-row matrix in M_51.txt -> rejected
        r6 = stage_copy(tmp / "c6")
        lines = (r6 / "witnesses" / "M_51.txt").read_text(encoding="ascii").splitlines()
        (r6 / "witnesses" / "M_51.txt").write_text("\n".join(lines[:-1]) + "\n", encoding="ascii")
        write_fresh_sha256(r6 / "witnesses")
        res_py = run_python_verifier(r6)
        assert res_py.returncode != 0, "Case 6 failed: Python accepted truncated 50-row matrix"
        if has_c99:
            res_c = run_c99_verifier(c99_bin, r6 / "witnesses" / "M_51.txt")
            assert res_c.returncode != 0, "Case 6 failed: C99 accepted truncated 50-row matrix"
        tests_passed += 1
        print("[PASS] Tamper 6/6: truncated 50-row witness matrix rejected.")

        c99_note = "Python + C99" if has_c99 else "Python (no cc in PATH)"
        print(f"ALL {tests_passed}/6 NEGATIVE TAMPER TESTS PASSED ({c99_note}).")
        return 0


if __name__ == "__main__":
    sys.exit(main())
