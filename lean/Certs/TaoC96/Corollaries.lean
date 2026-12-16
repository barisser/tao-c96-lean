import Mathlib

/-!
# Finite-order Caccetta–Häggkvist corollaries for Tao C96 (`Certs.TaoC96.Corollaries`)

The C96 density theorems (`logs/study_tao_c96.md`) say: if a digraph has out-degree
`δ⁺(D) ≥ c* · n` then it contains a directed triangle `C₃`. The *exact* Caccetta–Häggkvist
conjecture is the threshold `δ⁺(D) ≥ ⌈n/3⌉`. Since `⌈n/3⌉ = (n+2)/3` for `n ≡ 1 (mod 3)` and
`(n+1)/3` for `n ≡ 2 (mod 3)`, the density theorem implies the exact conjecture at order `n`
whenever `c* ≤ ⌈n/3⌉ / n`. This file verifies that rational inequality, by pure-kernel
`decide +kernel`, over the exact residue classes and orders claimed in the certificate README:

* CKLS premise, `c* = 677/2000`: orders `n ≡ 1 (mod 3)`, `n ≤ 127`, and `n ≡ 2 (mod 3)`, `n ≤ 62`;
* CSS  premise, `c* = 3387/10000`: orders `n ≡ 1 (mod 3)`, `n ≤ 124`, and `n ≡ 2 (mod 3)`, `n ≤ 62`.

(Cross-multiplying, `677/2000 ≤ (n+2)/(3n) ⇔ 31n ≤ 4000`, i.e. `n ≤ 129`, so the README's `127`
is a safe conservative cut; `3387/10000 ≤ (n+2)/(3n) ⇔ 161n ≤ 20000`, i.e. `n ≤ 124`, exact.)

Each theorem is a closed `Bool` computation over the exact rational payloads — no floating point,
no `native_decide`, no `sorry`. The full CH implication (density theorem ⇒ triangle) is the
flag-algebra bridge cited in the study log; here we certify only the finite-order arithmetic.
-/

namespace Certs.TaoC96

/-- CKLS C96 density constant `c* = 677/2000 = 0.3385`. -/
def cStarCKLS : ℚ := 677 / 2000

/-- CSS C96 density constant `c* = 3387/10000 = 0.3387`. -/
def cStarCSS : ℚ := 3387 / 10000

set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

/-- CKLS, `n ≡ 1 (mod 3)`, `1 ≤ n ≤ 127`: `c* ≤ (n+2)/(3n) = ⌈n/3⌉/n`. -/
theorem ckls_mod1_le_127 :
    ((List.range 128).drop 1).all
      (fun n => (! (n % 3 == 1)) || decide (cStarCKLS ≤ ((n : ℚ) + 2) / (3 * (n : ℚ)))) = true := by
  decide +kernel

/-- CKLS, `n ≡ 2 (mod 3)`, `1 ≤ n ≤ 62`: `c* ≤ (n+1)/(3n) = ⌈n/3⌉/n`. -/
theorem ckls_mod2_le_62 :
    ((List.range 63).drop 1).all
      (fun n => (! (n % 3 == 2)) || decide (cStarCKLS ≤ ((n : ℚ) + 1) / (3 * (n : ℚ)))) = true := by
  decide +kernel

/-- CSS, `n ≡ 1 (mod 3)`, `1 ≤ n ≤ 124`: `c* ≤ (n+2)/(3n) = ⌈n/3⌉/n`. -/
theorem css_mod1_le_124 :
    ((List.range 125).drop 1).all
      (fun n => (! (n % 3 == 1)) || decide (cStarCSS ≤ ((n : ℚ) + 2) / (3 * (n : ℚ)))) = true := by
  decide +kernel

/-- CSS, `n ≡ 2 (mod 3)`, `1 ≤ n ≤ 62`: `c* ≤ (n+1)/(3n) = ⌈n/3⌉/n`. -/
theorem css_mod2_le_62 :
    ((List.range 63).drop 1).all
      (fun n => (! (n % 3 == 2)) || decide (cStarCSS ≤ ((n : ℚ) + 1) / (3 * (n : ℚ)))) = true := by
  decide +kernel

end Certs.TaoC96