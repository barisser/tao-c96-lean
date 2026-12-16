# Tao C96 — standalone Lean 4 kernel verification

Kernel-checked Lean 4 re-verification of the exact-rational order-6 flag-algebra
**Caccetta–Häggkvist** certificate for the directed-triangle density constant **`C96`**
([Tao optimization-problems catalogue, constant `96a`]). Current state of the art:

$$C_{96} \le \tfrac{677}{2000} = 0.3385 \quad(\text{CKLS feedback-arc-set premise}),\qquad
C_{96} \le \tfrac{3387}{10000} = 0.3387 \quad(\text{pure CSS premise}),$$

for all finite simple oriented graphs, due to C. Xiang, *[Xia2026b]*
([aiXiv:2612.01073](https://aixiv.online/abs/2612.01073);
[certificate + verifiers @ `f6cbb24`](https://github.com/xccElephant/caccetta-haggkvist-f6/tree/f6cbb245adda7101940937bdcf5422ffec372cb7);
Zenodo [doi:10.5281/zenodo.24792731](https://doi.org/10.5281/zenodo.24792731)).

> **This repository does not improve the bound.** `0.3385` / `0.3387` are [Xia2026b]'s.
> What is added here is a **second, independent, mechanically checked** verification layer
> for that certificate, whose only prior check was the author's pure-Python
> `fractions.Fraction` verifier (`verify_f6_exact.py`). The Lean kernel independently
> confirms the certificate's Cholesky-factor validity, the positive-semidefiniteness of its
> sum-of-squares blocks, its AM–GM feedback-arc-set cones, and the finite-order
> Caccetta–Häggkvist corollaries — with **zero `sorry`, zero `native_decide`, zero
> `Lean.ofReduceBool`**.

## Provenance boundary (what is checked where)

The kernel layer deliberately checks only what is cheap and exact; the expensive
$O(n^3)$ Gram reconstruction is *compensated* on the Python side rather than forced through
`decide +kernel`. This boundary is stated explicitly so no reader infers that Lean proved
more than it checked.

| Claim | Checked by | How |
| ----- | ---------- | --- |
| Each block `L` is a lower-triangular integer matrix with positive diagonal (`rowLenOK`, `diagPosOK`) | **Lean kernel** | 86 × `decide +kernel` (O(n²) `List.getD` recurrences, proven by induction in `Check.lean`) |
| AM–GM cones `4·p·w ≥ μ²`, `p,w,μ ≥ 0` (`coneOK`) | **Lean kernel** | `decide +kernel` over `ckls_g2` (236) + `ckls_g3` (6), ×2 premises |
| Linear-induction coefficients nonnegative; exact payload lengths; metadata `D=D_L²>0`, `c*>1/3`, `β>0` | **Lean kernel** | `decide +kernel` |
| Gram matrix `A·Aᵀ` is positive semidefinite; scaled Gram `D⁻¹·L·Lᵀ` is PSD when `D>0` | **Lean kernel** | reusable Mathlib lemma `gram_posSemidef` + 86 per-block `PosSemidef` theorems |
| Finite-order corollary `c* ≤ ⌈n/3⌉/n` over the README's residue classes | **Lean kernel** | 4 × `decide +kernel` over exact rationals |
| `Q = L·Lᵀ` (the $O(n^3)$ Gram identity) and full Sylvester positive-definiteness | **Python** (compensating) | `scripts/tao_c96_replay.py`, exact integer Bareiss |
| The flag-algebra bridge from the PSD/cone/linear payloads to the density inequality `F(c*,H)<0`, hence `C96 ≤ c*` | **Python / cited** | [Xia2026b]; rechecked by the upstream `verify_f6_exact.py` |

## Layout

```
lean/Certs/TaoC96/Check.lean        Bool predicates + inductive bridge lemmas (hand-written)
lean/Certs/TaoC96/Cholesky.lean     reusable Gram-PSD mathematics (hand-written)
lean/Certs/TaoC96/Corollaries.lean  finite-order Caccetta–Häggkvist arithmetic (hand-written)
lean/Certs/TaoC96/Data.lean         GENERATED exact-integer certificate payloads
lean/Certs/TaoC96/CertChecks.lean   GENERATED 192 decide+kernel obligation theorems
lean/Certs/TaoC96/Theorems.lean     GENERATED 86 per-block PosSemidef theorems
lean/AxiomAudit.lean                prints the kernel axioms of representative theorems
scripts/tao_c96_gen_lean.py         deterministic generator (SHA-256-pinned sources)
scripts/tao_c96_replay.py           regeneration diff + independent Q=LLᵀ/Sylvester/AM-GM/CH recheck
certs/                              the two pinned source certificates (verbatim, see Pins)
```

## Reproduce

Requires `elan` and Python 3 (standard library only for the replay; no third-party packages).

```sh
# 0. toolchain + Mathlib, pinned to v4.36.0
lake update
lake exe cache get          # download precompiled Mathlib oleans
lake build                  # builds all six modules (minutes)

# 1. deterministic regeneration + independent compensating rechecks (~30 s)
#    - re-runs the generator and diffs Data/CertChecks/Theorems byte-for-byte
#    - recomputes Q = L·Lᵀ and the Cholesky PD identity det(Q)=(∏ diag L)² via Bareiss
#    - rechecks 4·p·w ≥ μ² on all cones and c* ≤ ⌈n/3⌉/n on all claimed orders
python3 scripts/tao_c96_replay.py \
  certs/cert_f6_monotone_ckls_0.3385.json.gz \
  certs/cert_f6_monotone_css_0.3387.json.gz \
  lean/Certs/TaoC96
# -> "REPLAY OK — all compensating checks passed"

# 2. kernel axiom audit (expect ONLY [propext, Classical.choice, Quot.sound])
lake env lean lean/AxiomAudit.lean
```

To regenerate the three generated `.lean` files from the pinned sources:

```sh
python3 scripts/tao_c96_gen_lean.py \
  certs/cert_f6_monotone_ckls_0.3385.json.gz \
  certs/cert_f6_monotone_css_0.3387.json.gz \
  lean/Certs/TaoC96
```

## Pins

Source certificates (verbatim copies of [Xia2026b] @ `f6cbb24`; SHA-256 as in the upstream
`SHA256SUMS.txt` and pinned in both scripts):

| file | SHA-256 |
| ---- | ------- |
| `cert_f6_monotone_ckls_0.3385.json.gz` | `35a64c128c5b86588e79cc19e5402bf845b8f9cc0513e2128da04273b5a90106` |
| `cert_f6_monotone_css_0.3387.json.gz`  | `8aa4f9764e6f0233e728aff9900c9e261a944b6c189abc26fd9b959b8a55f5bc` |

Lean modules (this repository):

| file | SHA-256 |
| ---- | ------- |
| `lean/Certs/TaoC96/Data.lean`        | `eb2d7bbb12d2293ccfbdad4b1d602cdf7d04f2a3c9d7b5a61aafef51c960b1b7` |
| `lean/Certs/TaoC96/CertChecks.lean`  | `98a517d55f224cadd41738b08909f231dc296403f7c7e14b6e174bd165f44817` |
| `lean/Certs/TaoC96/Theorems.lean`    | `69d8c9c66176e5771fbdef44045c3e626c21cbcbf52883306d7afff07c8a4353` |
| `lean/Certs/TaoC96/Cholesky.lean`    | `734b90aabf66993dab33702a8e23e51a0db828dbe06123e1b028543f00811722` |
| `lean/Certs/TaoC96/Corollaries.lean` | `0824acc10ea1d3a8408a0957dcc1f8a4b34f4f17b32ad6281fd8c8cb777a74d9` |
| `lean/Certs/TaoC96/Check.lean`       | `24071d170c4eee69fa8107e13ae35a701e1e1ee19325ce3a065884933ed3b911` |

Certificate statistics: 43 Cholesky blocks per premise (35 `L_f6_sos` + 1 `L_f5_lam` +
7 `L_f6_wsos`; largest `109×109`), `D_L = 10⁶`, `D = 10¹² = D_L²`, 1,429 out-regularity
identities, 4,549 + 699 sparse linear-induction coefficients, 236 + 6 AM–GM cones.

## Relationship to the source

The generated payloads are the exact integer contents of [Xia2026b]'s two JSON certificates;
`Q = L·Lᵀ` is deliberately **not** embedded (positive-definiteness is derived from the
triangular factor in `Cholesky.lean`, and the Gram identity is rechecked in Python). The
upstream `verify_f6_exact.py` and its independent zero-shared-code audit remain the
authority on the flag-algebra bridge; this repository adds an orthogonal kernel-checked
layer over the same pinned data. A fuller study log and knowledge-base card live in the
author's `aiscience` repository (private); the verifiable artifact is this repository.

## License

The Lean modules and scripts in this repository are released under the **MIT** license (see
`LICENSE`). The two `certs/*.json.gz` files are verbatim copies of [Xia2026b]'s
dual-licensed certificates and retain their upstream terms; they are cited, not relicensed.