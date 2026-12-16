import Certs.TaoC96.CertChecks
import Certs.TaoC96.Cholesky

/-!
# Positive-Semidefiniteness Theorems for the ckls C96 certificate blocks (`Certs.TaoC96.Theorems`)

Each of the 43 exact-integer Cholesky blocks of the certificate has positive-semidefinite scaled
Gram quadratic form `D^-1 * L * L^T` (the property the sum-of-squares certificate needs), by the
reusable Gram positive-semidefiniteness lemma `posSemidef_scaledGram` in `Cholesky.lean`; the scale
`D > 0` is discharged by a pure-kernel `decide +kernel` over the generated exact data.
-/

namespace Certs.TaoC96


set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

theorem ckls_e33_posSemidef : (scaledGram ckls.e33 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.e33 ckls.D (by decide +kernel)

theorem ckls_beta44_posSemidef : (scaledGram ckls.beta44 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.beta44 ckls.D (by decide +kernel)

theorem ckls_ne44_posSemidef : (scaledGram ckls.ne44 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.ne44 ckls.D (by decide +kernel)

theorem ckls_t4_0_posSemidef : (scaledGram ckls.t4_0 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_0 ckls.D (by decide +kernel)

theorem ckls_t4_1_posSemidef : (scaledGram ckls.t4_1 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_1 ckls.D (by decide +kernel)

theorem ckls_t4_2_posSemidef : (scaledGram ckls.t4_2 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_2 ckls.D (by decide +kernel)

theorem ckls_t4_3_posSemidef : (scaledGram ckls.t4_3 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_3 ckls.D (by decide +kernel)

theorem ckls_t4_4_posSemidef : (scaledGram ckls.t4_4 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_4 ckls.D (by decide +kernel)

theorem ckls_t4_5_posSemidef : (scaledGram ckls.t4_5 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_5 ckls.D (by decide +kernel)

theorem ckls_t4_6_posSemidef : (scaledGram ckls.t4_6 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_6 ckls.D (by decide +kernel)

theorem ckls_t4_7_posSemidef : (scaledGram ckls.t4_7 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_7 ckls.D (by decide +kernel)

theorem ckls_t4_8_posSemidef : (scaledGram ckls.t4_8 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_8 ckls.D (by decide +kernel)

theorem ckls_t4_9_posSemidef : (scaledGram ckls.t4_9 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_9 ckls.D (by decide +kernel)

theorem ckls_t4_10_posSemidef : (scaledGram ckls.t4_10 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_10 ckls.D (by decide +kernel)

theorem ckls_t4_11_posSemidef : (scaledGram ckls.t4_11 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_11 ckls.D (by decide +kernel)

theorem ckls_t4_12_posSemidef : (scaledGram ckls.t4_12 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_12 ckls.D (by decide +kernel)

theorem ckls_t4_13_posSemidef : (scaledGram ckls.t4_13 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_13 ckls.D (by decide +kernel)

theorem ckls_t4_14_posSemidef : (scaledGram ckls.t4_14 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_14 ckls.D (by decide +kernel)

theorem ckls_t4_15_posSemidef : (scaledGram ckls.t4_15 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_15 ckls.D (by decide +kernel)

theorem ckls_t4_16_posSemidef : (scaledGram ckls.t4_16 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_16 ckls.D (by decide +kernel)

theorem ckls_t4_17_posSemidef : (scaledGram ckls.t4_17 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_17 ckls.D (by decide +kernel)

theorem ckls_t4_18_posSemidef : (scaledGram ckls.t4_18 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_18 ckls.D (by decide +kernel)

theorem ckls_t4_19_posSemidef : (scaledGram ckls.t4_19 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_19 ckls.D (by decide +kernel)

theorem ckls_t4_20_posSemidef : (scaledGram ckls.t4_20 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_20 ckls.D (by decide +kernel)

theorem ckls_t4_21_posSemidef : (scaledGram ckls.t4_21 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_21 ckls.D (by decide +kernel)

theorem ckls_t4_22_posSemidef : (scaledGram ckls.t4_22 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_22 ckls.D (by decide +kernel)

theorem ckls_t4_23_posSemidef : (scaledGram ckls.t4_23 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_23 ckls.D (by decide +kernel)

theorem ckls_t4_24_posSemidef : (scaledGram ckls.t4_24 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_24 ckls.D (by decide +kernel)

theorem ckls_t4_25_posSemidef : (scaledGram ckls.t4_25 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_25 ckls.D (by decide +kernel)

theorem ckls_t4_26_posSemidef : (scaledGram ckls.t4_26 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_26 ckls.D (by decide +kernel)

theorem ckls_t4_27_posSemidef : (scaledGram ckls.t4_27 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_27 ckls.D (by decide +kernel)

theorem ckls_t4_28_posSemidef : (scaledGram ckls.t4_28 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_28 ckls.D (by decide +kernel)

theorem ckls_t4_29_posSemidef : (scaledGram ckls.t4_29 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_29 ckls.D (by decide +kernel)

theorem ckls_t4_30_posSemidef : (scaledGram ckls.t4_30 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_30 ckls.D (by decide +kernel)

theorem ckls_t4_31_posSemidef : (scaledGram ckls.t4_31 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t4_31 ckls.D (by decide +kernel)

theorem ckls_f5lam_posSemidef : (scaledGram ckls.f5lam ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.f5lam ckls.D (by decide +kernel)

theorem ckls_t3_2_fsig_posSemidef : (scaledGram ckls.t3_2_fsig ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t3_2_fsig ckls.D (by decide +kernel)

theorem ckls_t3_2_fbeta_0to2_posSemidef : (scaledGram ckls.t3_2_fbeta_0to2 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t3_2_fbeta_0to2 ckls.D (by decide +kernel)

theorem ckls_t3_3_fbeta_0to2_posSemidef : (scaledGram ckls.t3_3_fbeta_0to2 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t3_3_fbeta_0to2 ckls.D (by decide +kernel)

theorem ckls_t3_3_fbeta_2to1_posSemidef : (scaledGram ckls.t3_3_fbeta_2to1 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t3_3_fbeta_2to1 ckls.D (by decide +kernel)

theorem ckls_t3_4_fbeta_2to0_posSemidef : (scaledGram ckls.t3_4_fbeta_2to0 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t3_4_fbeta_2to0 ckls.D (by decide +kernel)

theorem ckls_t3_5_fsig_posSemidef : (scaledGram ckls.t3_5_fsig ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t3_5_fsig ckls.D (by decide +kernel)

theorem ckls_t3_5_fbeta_0to2_posSemidef : (scaledGram ckls.t3_5_fbeta_0to2 ckls.D).PosSemidef :=
  posSemidef_scaledGram ckls.t3_5_fbeta_0to2 ckls.D (by decide +kernel)




set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

theorem css_e33_posSemidef : (scaledGram css.e33 css.D).PosSemidef :=
  posSemidef_scaledGram css.e33 css.D (by decide +kernel)

theorem css_beta44_posSemidef : (scaledGram css.beta44 css.D).PosSemidef :=
  posSemidef_scaledGram css.beta44 css.D (by decide +kernel)

theorem css_ne44_posSemidef : (scaledGram css.ne44 css.D).PosSemidef :=
  posSemidef_scaledGram css.ne44 css.D (by decide +kernel)

theorem css_t4_0_posSemidef : (scaledGram css.t4_0 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_0 css.D (by decide +kernel)

theorem css_t4_1_posSemidef : (scaledGram css.t4_1 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_1 css.D (by decide +kernel)

theorem css_t4_2_posSemidef : (scaledGram css.t4_2 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_2 css.D (by decide +kernel)

theorem css_t4_3_posSemidef : (scaledGram css.t4_3 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_3 css.D (by decide +kernel)

theorem css_t4_4_posSemidef : (scaledGram css.t4_4 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_4 css.D (by decide +kernel)

theorem css_t4_5_posSemidef : (scaledGram css.t4_5 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_5 css.D (by decide +kernel)

theorem css_t4_6_posSemidef : (scaledGram css.t4_6 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_6 css.D (by decide +kernel)

theorem css_t4_7_posSemidef : (scaledGram css.t4_7 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_7 css.D (by decide +kernel)

theorem css_t4_8_posSemidef : (scaledGram css.t4_8 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_8 css.D (by decide +kernel)

theorem css_t4_9_posSemidef : (scaledGram css.t4_9 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_9 css.D (by decide +kernel)

theorem css_t4_10_posSemidef : (scaledGram css.t4_10 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_10 css.D (by decide +kernel)

theorem css_t4_11_posSemidef : (scaledGram css.t4_11 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_11 css.D (by decide +kernel)

theorem css_t4_12_posSemidef : (scaledGram css.t4_12 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_12 css.D (by decide +kernel)

theorem css_t4_13_posSemidef : (scaledGram css.t4_13 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_13 css.D (by decide +kernel)

theorem css_t4_14_posSemidef : (scaledGram css.t4_14 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_14 css.D (by decide +kernel)

theorem css_t4_15_posSemidef : (scaledGram css.t4_15 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_15 css.D (by decide +kernel)

theorem css_t4_16_posSemidef : (scaledGram css.t4_16 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_16 css.D (by decide +kernel)

theorem css_t4_17_posSemidef : (scaledGram css.t4_17 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_17 css.D (by decide +kernel)

theorem css_t4_18_posSemidef : (scaledGram css.t4_18 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_18 css.D (by decide +kernel)

theorem css_t4_19_posSemidef : (scaledGram css.t4_19 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_19 css.D (by decide +kernel)

theorem css_t4_20_posSemidef : (scaledGram css.t4_20 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_20 css.D (by decide +kernel)

theorem css_t4_21_posSemidef : (scaledGram css.t4_21 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_21 css.D (by decide +kernel)

theorem css_t4_22_posSemidef : (scaledGram css.t4_22 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_22 css.D (by decide +kernel)

theorem css_t4_23_posSemidef : (scaledGram css.t4_23 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_23 css.D (by decide +kernel)

theorem css_t4_24_posSemidef : (scaledGram css.t4_24 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_24 css.D (by decide +kernel)

theorem css_t4_25_posSemidef : (scaledGram css.t4_25 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_25 css.D (by decide +kernel)

theorem css_t4_26_posSemidef : (scaledGram css.t4_26 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_26 css.D (by decide +kernel)

theorem css_t4_27_posSemidef : (scaledGram css.t4_27 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_27 css.D (by decide +kernel)

theorem css_t4_28_posSemidef : (scaledGram css.t4_28 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_28 css.D (by decide +kernel)

theorem css_t4_29_posSemidef : (scaledGram css.t4_29 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_29 css.D (by decide +kernel)

theorem css_t4_30_posSemidef : (scaledGram css.t4_30 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_30 css.D (by decide +kernel)

theorem css_t4_31_posSemidef : (scaledGram css.t4_31 css.D).PosSemidef :=
  posSemidef_scaledGram css.t4_31 css.D (by decide +kernel)

theorem css_f5lam_posSemidef : (scaledGram css.f5lam css.D).PosSemidef :=
  posSemidef_scaledGram css.f5lam css.D (by decide +kernel)

theorem css_t3_2_fsig_posSemidef : (scaledGram css.t3_2_fsig css.D).PosSemidef :=
  posSemidef_scaledGram css.t3_2_fsig css.D (by decide +kernel)

theorem css_t3_2_fbeta_0to2_posSemidef : (scaledGram css.t3_2_fbeta_0to2 css.D).PosSemidef :=
  posSemidef_scaledGram css.t3_2_fbeta_0to2 css.D (by decide +kernel)

theorem css_t3_3_fbeta_0to2_posSemidef : (scaledGram css.t3_3_fbeta_0to2 css.D).PosSemidef :=
  posSemidef_scaledGram css.t3_3_fbeta_0to2 css.D (by decide +kernel)

theorem css_t3_3_fbeta_2to1_posSemidef : (scaledGram css.t3_3_fbeta_2to1 css.D).PosSemidef :=
  posSemidef_scaledGram css.t3_3_fbeta_2to1 css.D (by decide +kernel)

theorem css_t3_4_fbeta_2to0_posSemidef : (scaledGram css.t3_4_fbeta_2to0 css.D).PosSemidef :=
  posSemidef_scaledGram css.t3_4_fbeta_2to0 css.D (by decide +kernel)

theorem css_t3_5_fsig_posSemidef : (scaledGram css.t3_5_fsig css.D).PosSemidef :=
  posSemidef_scaledGram css.t3_5_fsig css.D (by decide +kernel)

theorem css_t3_5_fbeta_0to2_posSemidef : (scaledGram css.t3_5_fbeta_0to2 css.D).PosSemidef :=
  posSemidef_scaledGram css.t3_5_fbeta_0to2 css.D (by decide +kernel)

end Certs.TaoC96
