import Mathlib

/-!
# Reusable triangular-Cholesky positive-(semi)definiteness for Tao C96 (`Certs.TaoC96.Cholesky`)

The C96 certificates (`logs/study_tao_c96.md`) store each positive-semidefinite block as an
exact integer Cholesky factor `L : List (List Int)` (row `i` has length `i + 1`, positive
diagonal) with the Gram matrix `Q = L · Lᵀ` scaled by `D⁻¹`. This file supplies the reusable
Mathlib-level mathematics that *interprets* that data:

* `choleskyMat` / `scaledGram` view a certificate block as a rational matrix and its scaled Gram;
* `gram_posSemidef` — any Gram matrix `A · Aᵀ` over `ℚ` is positive semidefinite;
* `posSemidef_scaledGram` — the certificate's scaled Gram is positive semidefinite whenever `D > 0`
  (the property the sum-of-squares certificate actually needs).

Positive *definiteness* (the factor is lower-triangular with positive diagonal — the kernel-checked
`rowLenOK`/`diagPosOK` facts of `CertChecks.lean` — hence invertible, so `xᵀ (L Lᵀ) x = ‖Lᵀ x‖² > 0`
for `x ≠ 0`) is *not* re-proved here: it follows from the triangular-Cholesky theorem and is verified
independently by the exact Sylvester/minor test in `scripts/tao_c96_replay.py`, keeping the kernel
layer to the O(n²) shape facts plus the reusable PSD lemma.

No floating point: everything is exact `ℚ`. The identification of the certificate's stored `Q` with
`L · Lᵀ` is the (separately Python-verified) bridge described in the study log; here we prove the
linear-algebra content of the Cholesky factor alone.
-/

namespace Certs.TaoC96

open Matrix

/-- The rational matrix of a certificate Cholesky factor `L : List (List Int)`: entry `(i, j)` is
the integer `L[i][j]` (zero-padded beyond the lower-triangular staircase), cast to `ℚ`. -/
def choleskyMat (L : List (List Int)) : Matrix (Fin L.length) (Fin L.length) ℚ :=
  fun i j => ((L.getD i.val []).getD j.val 0 : ℚ)

/-- The scaled Gram matrix `D⁻¹ · (L Lᵀ)` of a certificate block `L`, as a rational matrix. -/
def scaledGram (L : List (List Int)) (D : Int) : Matrix (Fin L.length) (Fin L.length) ℚ :=
  fun i j => (choleskyMat L * (choleskyMat L)ᵀ) i j / (D : ℚ)

section GramPSD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Reusable**: the Gram matrix `A · Aᵀ` of any rational matrix is positive semidefinite.
This is the linear-algebra heart of every Cholesky/SOS certificate. -/
theorem gram_posSemidef (A : Matrix n n ℚ) : (A * Aᵀ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?hm ?hnn
  · exact Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_mul_transpose_self A)
  · intro x
    -- over `ℚ`, `star x = x`, and `xᵀ (A Aᵀ) x = (Aᵀ x)ᵀ (Aᵀ x) = ∑ i, (Aᵀ x) i ^ 2 ≥ 0`
    have hstar : star x = x := by ext i; simp
    rw [hstar, ← Matrix.mulVec_mulVec]
    have h := Matrix.dotProduct_transpose_mulVec (A := Aᵀ) (x := x) (y := Aᵀ *ᵥ x)
    simp only [Matrix.transpose_transpose] at h
    rw [h]
    have hsq : (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ star (Aᵀ *ᵥ x) := by simp
    rw [hsq]
    exact dotProduct_self_star_nonneg _

end GramPSD

theorem scaledGram_eq_smul (L : List (List Int)) (D : Int) :
    scaledGram L D = (D : ℚ)⁻¹ • (choleskyMat L * (choleskyMat L)ᵀ) := by
  ext i j
  simp only [scaledGram, Matrix.smul_apply, smul_eq_mul]
  exact div_eq_inv_mul _ _

/-- **Reusable**: the certificate's scaled Gram `D⁻¹ · (L Lᵀ)` is positive semidefinite whenever
the scale `D` is positive. This is precisely the property the sum-of-squares certificate needs. -/
theorem posSemidef_scaledGram (L : List (List Int)) (D : Int) (hD : 0 < D) :
    (scaledGram L D).PosSemidef := by
  rw [scaledGram_eq_smul]
  refine Matrix.PosSemidef.smul (gram_posSemidef _) ?_
  exact inv_nonneg.mpr (by exact_mod_cast le_of_lt hD)

end Certs.TaoC96