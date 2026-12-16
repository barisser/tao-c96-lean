import Certs

/-!
# Axiom audit for the Tao C96 verification artifact

Run with:

```sh
lake env lean lean/AxiomAudit.lean
```

Every line below must report a dependency on **only** `[propext, Classical.choice,
Quot.sound]` — in particular **no** `sorryAx`, **no** `Lean.ofReduceBool` (so no
`native_decide`), and **no** `Lean.trustCompiler`. The certificate obligations are discharged
by `decide +kernel` (kernel-checked reduction), not by the compiler.
-/

open Certs.TaoC96

-- Reusable linear-algebra core (Cholesky.lean)
#print axioms gram_posSemidef
#print axioms posSemidef_scaledGram

-- Kernel-checked certificate-shape / cone / metadata obligations (CertChecks.lean)
#print axioms ckls_ne44_shapeOK
#print axioms ckls_ne44_diagOK
#print axioms ckls_g2_conesOK
#print axioms ckls_g3_conesOK
#print axioms ckls_lin6_nonneg
#print axioms ckls_metaOK

-- Per-block positive-semidefiniteness of the scaled Gram (Theorems.lean)
#print axioms ckls_e33_posSemidef
#print axioms ckls_ne44_posSemidef
#print axioms css_ne44_posSemidef
#print axioms css_beta44_posSemidef

-- Finite-order Caccetta–Häggkvist corollary arithmetic (Corollaries.lean)
#print axioms ckls_mod1_le_127
#print axioms ckls_mod2_le_62
#print axioms css_mod1_le_124
#print axioms css_mod2_le_62