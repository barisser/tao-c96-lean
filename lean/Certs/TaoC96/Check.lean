import Mathlib.Tactic

/-!
# Exact-Rational Certificate Data Checks for Tao C96 (`Certs.TaoC96.Check`)

Closed `Bool` predicates over the generated exact-integer certificate payloads
(see `Certs.TaoC96.Data` and `logs/study_tao_c96.md`):

* `rowLenOK` / `diagPosOK` — a list-of-lists is a square lower-triangular shape whose
  diagonal entries are `≥ 1` (the integer Cholesky convention of [Xia2026b]);
* `coneOK` — AM–GM cone validity `p, w, mu ≥ 0 ∧ mu² ≤ 4·p·w`;
* `linNonnegOK` — nonnegativity of sparse linear-inequality coefficients;
* `metaOK` — certificate metadata sanity (`D = DL² > 0`, `c* > 1/3`, `beta > 0`).

All certificate obligations in `CertChecks.lean` are `decide +kernel` closures of these
predicates over the pinned data; no floating point is involved anywhere.
-/

namespace Certs.TaoC96

/-- `rowLenOK_go rs i`: every row `j` of `rs` has length exactly `i + j + 1`
(the lower-triangular staircase convention, offset by `i`). -/
def rowLenOK_go (rs : List (List Int)) (i : Nat) : Bool :=
  match rs with
  | [] => true
  | r :: rest => (r.length == i + 1) && rowLenOK_go rest (i + 1)

/-- `diagPosOK_go rs i`: the `j`-th diagonal entry `rs[j][j]` is `≥ 1` for every row `j`. -/
def diagPosOK_go (rs : List (List Int)) (i : Nat) : Bool :=
  match rs with
  | [] => true
  | r :: rest => (1 ≤ r.getD i 0) && diagPosOK_go rest (i + 1)

/-- Row-staircase shape check for a full certificate block (offset 0). -/
def rowLenOK (L : List (List Int)) : Bool := rowLenOK_go L 0

/-- Positive-diagonal check for a full certificate block (offset 0). -/
def diagPosOK (L : List (List Int)) : Bool := diagPosOK_go L 0

/-- AM–GM cone validity for a CKLS feedback-arc-set cone payload `(idx, p, w, mu)`:
`p ≥ 0`, `w ≥ 0`, `mu ≥ 0` and `mu² ≤ 4·p·w` (exact integer arithmetic). -/
def coneOK (cs : List (Int × Int × Int × Int)) : Bool :=
  cs.all fun ⟨_, p, w, mu⟩ => 0 ≤ p && 0 ≤ w && 0 ≤ mu && mu * mu ≤ 4 * p * w

/-- Nonnegativity of every sparse coefficient in a linear-inequality payload `(idx, v)`. -/
def linNonnegOK (ps : List (Int × Int)) : Bool :=
  ps.all fun ⟨_, v⟩ => 0 ≤ v

/-- Certificate metadata sanity: `D = DL² > 0`, `DL > 0`, `c* = cNum/cDen > 1/3` and
`beta = bNum/bDen > 0`, all in exact integer cross-multiplied form. -/
def metaOK (cNum cDen bNum bDen DL D : Int) : Bool :=
  0 < cNum && 0 < cDen && cDen < 3 * cNum && 0 < bNum && 0 < bDen && 0 < DL &&
    D == DL * DL && 0 < D

section Lemmas

theorem rowLenOK_go_nil (i : Nat) : rowLenOK_go [] i = true := by simp [rowLenOK_go]

theorem rowLenOK_go_cons {r : List Int} {rest : List (List Int)} {i : Nat} :
    rowLenOK_go (r :: rest) i = true ↔
      ((r.length == i + 1) = true ∧ rowLenOK_go rest (i + 1) = true) := by
  simp [rowLenOK_go]

/-- Shape bridge: if `rowLenOK_go rs i = true`, row `j` of `rs` (for `j < rs.length`) has
length exactly `i + j + 1` (the lower-triangular staircase, offset by `i`). -/
theorem rowLenOK_go_getD_length : ∀ (rs : List (List Int)) (i : Nat),
    rowLenOK_go rs i = true →
      ∀ (j : Nat), j < rs.length → (rs.getD j []).length = i + j + 1 := by
  intro rs
  induction rs with
  | nil => intro i _ j hj; exact absurd hj (by simp)
  | cons r rest ih =>
    intro i h j hj
    obtain ⟨hr, hrest⟩ := (rowLenOK_go_cons (i := i)).mp h
    have hr' : r.length = i + 1 := Nat.eq_of_beq_eq_true hr
    cases j with
    | zero =>
      have h1 : (r :: rest).getD 0 [] = r := by simp
      rw [h1]; omega
    | succ j =>
      have hj' : j < rest.length := by have := hj; simp at this; omega
      have hd : (r :: rest).getD (j + 1) [] = rest.getD j [] := by simp
      have hrec := ih (i + 1) hrest j hj'
      rw [hd]; omega

theorem diagPosOK_go_cons {r : List Int} {rest : List (List Int)} {i : Nat} :
    diagPosOK_go (r :: rest) i = true ↔
      ((1 ≤ r.getD i 0) ∧ diagPosOK_go rest (i + 1) = true) := by
  simp [diagPosOK_go]

/-- Diagonal bridge: if `diagPosOK_go rs i = true`, the entry of row `j` at column `i + j`
is `≥ 1` (for `j < rs.length`). Instantiating `i := 0` gives the positive main diagonal. -/
theorem diagPosOK_go_getD_le : ∀ (rs : List (List Int)) (i : Nat),
    diagPosOK_go rs i = true →
      ∀ (j : Nat), j < rs.length → 1 ≤ (rs.getD j []).getD (i + j) 0 := by
  intro rs
  induction rs with
  | nil => intro i _ j hj; exact absurd hj (by simp)
  | cons r rest ih =>
    intro i h j hj
    obtain ⟨hr, hrest⟩ := (diagPosOK_go_cons (i := i)).mp h
    cases j with
    | zero => simpa using hr
    | succ j =>
      have hj' : j < rest.length := by have := hj; simp at this; omega
      have hd : (r :: rest).getD (j + 1) [] = rest.getD j [] := by simp
      have hidx : i + (j + 1) = i + 1 + j := by omega
      have hrec := ih (i + 1) hrest j hj'
      rw [hd, hidx]; exact hrec

end Lemmas

end Certs.TaoC96