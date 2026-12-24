# End-to-End Lean 4 Formal Verification of a Compact Order-51 Ehlich Block-Gram Matrix ($|\det M_{51}| = 2^{98} \cdot 3^{29}$) and Its Hadamard-Inequivalent Transpose

[![CI Verification](https://github.com/ivan-fr/hadamard-maxdet-51-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/hadamard-maxdet-51-lean4/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Release:** `v1.1.0` (December 24, 2026)

This repository presents an explicit $51 \times 51$ $\{-1, +1\}$ matrix $M_{51}$ and its end-to-end formal verification in **Lean 4.37.0 + Mathlib v4.37.0** for the Hadamard maximal determinant problem at order $n = 51$:

$$|\det M_{51}| = 2^{98} \cdot 3^{29}, \qquad D(M_{51}) = \frac{|\det M_{51}|}{2^{50}} = 19{,}317{,}733{,}870{,}423{,}975{,}124{,}426{,}293{,}248 = 2916 \cdot 12^{23}.$$

This surpasses the published August–October 2026 learning-based benchmark of Butbaia, Gukov, et al. (*New Records for the Hadamard Maximal Determinant Problem*, `arXiv:2608.22518v3`, $D = 17{,}776{,}121{,}037{,}665{,}193{,}653{,}653{,}203{,}125$) by **`+8.672380%`** and William Orrick's archived 2019 table entry by **`+12.046955%`**, achieving Ehlich ratio $R_E = D / E_{51} = \mathbf{0.953675}$.

> **Priority & Scope Note (Updated in v1.1.0):** This repository does **not** claim the overall world record at order $n = 51$. On [EinsteinArena](https://einsteinarena.com) (problem 27) and [Leaps in Bounds](https://leapsinbounds.org/constants/hadamard-maxdet-51/), `kgrey` independently achieved the same determinant $|\det| = 2^{98} \cdot 3^{29}$ on November 15, 2026, and subsequently established a higher lower bound on November 22, 2026 (submission `#3075`, a $3\times 3$ array of $17\times 17$ circulants): $D = 19{,}479{,}739{,}192{,}299{,}155{,}866{,}376{,}989{,}705$ ($R_E = 0.961673$, $+0.838635\%$ above $M_{51}$; `Witness` also reached $|\det| \approx 2.19288 \times 10^{43}$ on November 22, 2026). The distinct contributions of this work are: (i) the **end-to-end pure-kernel Lean 4.37.0 formal proof** (general 4-block Ehlich Schur determinant, SWAR popcount soundness, Gram identity, and exact determinant), (ii) the **compact 179-bit $\mathbb{Z}_3 \times \mathbb{Z}_5$ block-circulant construction** realizing $G_{\mathrm{Ehlich}}([15,15,15,6])$, (iii) the **formal Lean 4 proof of Hadamard inequivalence** between $M_{51}$ and $M_{51}^\top$ despite switching-equivalent Gram matrices, and (iv) the four-stack exact verification suite and $n \equiv 3 \pmod{4}$ structural census.

---

## Summary of Certified Results

| Construction / Bound | Normalized $D = |\det| / 2^{50}$ | Ehlich Ratio $R_E$ | vs. Butbaia–Gukov (Oct 2026) |
| :--- | :---: | :---: | :---: |
| Orrick (2019, Type 0 bordered 2-circulant) | `17,240,748,636,787,425,652,496,176,509` | `0.851139` | `-3.0117%` |
| Butbaia–Gukov et al. (Oct 2026, `arXiv:2608.22518v3`) | `17,776,121,037,665,193,653,653,203,125` | `0.877569` | baseline |
| **This work ($M_{51}$ and $M_{51}^\top$; 4-block Ehlich `[15,15,15,6]`, Lean 4; matches `kgrey` Nov 15)** | **`19,317,733,870,423,975,124,426,293,248`** | **`0.953675`** | **`+8.672380%`** |
| `kgrey` (Nov 22, 2026, EinsteinArena `#3075` / Leaps in Bounds, $3\times 17$ circulants — best known) | `19,479,739,192,299,155,866,376,989,705` | `0.961673` | `+9.5837%` |
| 4-block Ehlich theoretical optimum `[13,13,13,12]` | $1.957383 \times 10^{28}$ (non-integer) | `0.966318` | `+10.11%` |
| Global Ehlich upper bound $E_{51}$ ($s^* = 6$, `[9,9,9,8,8,8]`) | $2.025610 \times 10^{28}$ (non-integer) | `1.000000` | `+13.95%` |

### Key Mathematical & Formal-Verification Highlights

1. **Exact 4-block Ehlich Gram matrix:** $M_{51} M_{51}^\top = G_{\mathrm{Ehlich}}([15, 15, 15, 6])$, with diagonal $51$, intra-block off-diagonal $+3$, and inter-block off-diagonal $-1$, yielding $\det G_{\mathrm{Ehlich}} = 48^{47} \cdot 108^3 \cdot 36 = (2^{98} \cdot 3^{29})^2$ via an exact $(51+4)\times(51+4)$ block Schur complement.
2. **Compact 179-bit $\mathbb{Z}_3 \times \mathbb{Z}_5$ block-circulant construction:** All 2,601 entries of $M_{51}$ are generated identically from 43 generator vectors (179 free bits) under the orbit decomposition $51 = 15 + 15 + 15 + 1 + 5$ (`witnesses/M_51_generators.json`).
3. **Second Hadamard-inequivalent witness ($M_{51}^\top$):** Although $M_{51}^\top M_{51} \neq M_{51} M_{51}^\top$ is switching-equivalent to $G_{\mathrm{Ehlich}}([15,15,15,6])$, we prove formally in Lean 4 that no signed permutation matrices $P, Q$ satisfy $P M_{51} Q = M_{51}^\top$, separated by the 4-way row profile $P_4$ on the unique size-6 Ehlich block (`{3^{15}}` for $M_{51}$ vs. `{3^{10}, 21^5}` for $M_{51}^\top$).
4. **Zero-gap pure-kernel Lean 4.37.0 + Mathlib v4.37.0 proof:** Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings. All 8 certified theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
5. **Four independent verification stacks + 6-case negative tamper suite:** Lean 4.37.0 + Mathlib v4.37.0 (all 6 internal boolean checkers bridged by universal `*_sound` theorems), zero-dependency Python 3 exact fraction-free Bareiss, standalone C99 10-prime 310-bit CRT (`-Wall -Wextra -Werror`), pure-stdlib Julia `BigInt` Bareiss, and `verifiers/test_negative_tamper.py` (6/6 adversarial mutations rejected).

---

## Quick Verification

### 1. SHA-256 Manifest, Python Exact Bareiss, Negative Tamper Suite & Lean Witness Sync
```bash
(cd witnesses && shasum -a 256 -c SHA256SUMS)
python3 verifiers/verify_exact.py
python3 verifiers/test_negative_tamper.py
python3 lean/bind.py
```

### 2. Standalone C99 10-Prime 310-Bit CRT Verifier
```bash
cc -O3 -std=c99 -Wall -Wextra -Werror verifiers/verify_c99.c -o verify_c99
./verify_c99 witnesses/M_51.txt
```

### 3. Pure-Stdlib Julia `BigInt` Bareiss Verifier
```bash
julia --startup-file=no verifiers/verify_julia.jl
```

### 4. Pure-Kernel Lean 4.37.0 + Mathlib v4.37.0 Build & Strict Axiom Audit
```bash
cd lean
lake exe cache get Mathlib.LinearAlgebra.Matrix.Determinant.Basic \
  Mathlib.LinearAlgebra.Matrix.Block \
  Mathlib.LinearAlgebra.Matrix.SchurComplement \
  Mathlib.Tactic
lake build
lake env lean CheckAxioms.lean > actual.txt
diff -u expected.txt actual.txt
```

All eight audited theorems (`ehlichGramInt_det_four_blocks`, `ehlich_det_51`, `pop64_eq_bitCount`, `M_51_gram`, `M_51_abs_det`, `exists_hadamard_maxdet_record_n51`, `exists_inequivalent_transpose_n51`, and `M_51_eq_generated`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## Repository Structure

```text
hadamard-maxdet-51-lean4/
├── witnesses/
│   ├── M_51.txt                         # Explicit 51 x 51 +/-1 witness matrix
│   ├── M_51_generators.json             # 179-bit Z_3 x Z_5 block-circulant generators
│   └── SHA256SUMS                       # Cryptographic SHA-256 digests
├── verifiers/
│   ├── verify_exact.py                  # Zero-dep Python exact Bareiss verifier
│   ├── test_negative_tamper.py          # 6-case adversarial negative tamper suite
│   ├── verify_c99.c                     # Standalone C99 10-prime 310-bit CRT verifier
│   └── verify_julia.jl                  # Pure-stdlib Julia BigInt Bareiss verifier
├── lean/
│   ├── lean-toolchain                   # leanprover/lean4:v4.37.0
│   ├── lakefile.toml                    # Mathlib v4.37.0 manifest
│   ├── Hadamard51.lean                  # Root library import
│   ├── CheckAxioms.lean                 # Strict axiom audit script
│   ├── expected.txt                     # Expected axiom audit output
│   ├── bind.py                          # Byte-for-byte witnesses <-> Lean sync checker
│   └── Hadamard51/
│       ├── EhlichDet.lean               # General 4-block Ehlich Schur determinant theorem
│       └── Witness51.lean               # SWAR popcount + determinant + inequivalence + generator proofs
├── paper/
│   ├── Hadamard_MaxDet_51.tex           # Publication-grade preprint (pure 7-bit ASCII)
│   ├── Hadamard_MaxDet_51.pdf           # Compiled PDF preprint (0 warnings)
│   ├── generate_figures.py              # Script reproducing the 3 vector PDF figures
│   └── figures/                         # 3 vector PDF mathematical plots
├── .github/workflows/ci.yml             # 5-job cross-checked CI (Python, C99, Julia, Lean, Paper)
├── CITATION.cff
├── LICENSE
└── README.md
```

---

## Citation

See [`CITATION.cff`](CITATION.cff) or cite:

```bibtex
@misc{Besevic2026Hadamard51,
  author       = {Be\v{s}evi\'{c}, Ivan},
  title        = {End-to-End Lean 4 Formal Verification of a Compact Order-51 Ehlich Block-Gram Matrix ($|\det M_{51}| = 2^{98}\cdot 3^{29}$) and Its Hadamard-Inequivalent Transpose},
  year         = {2026},
  howpublished = {\url{https://github.com/ivan-fr/hadamard-maxdet-51-lean4}}
}
```
