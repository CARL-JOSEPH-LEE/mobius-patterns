module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Rows

@[expose] public section

/-! Sections 1 and 5. Real multilinear expansions on the entire Boolean
cube, with no restrictions on the constant term or the number of variables.
All subsequent counts use the unique coefficients constructed here. -/

open Finset Matrix MobiusPattern
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X] [Fintype X]

abbrev Cube (X : Type) := Finset X
abbrev Fn (X : Type) := Cube X → ℝ

def Boolean (f : Fn X) : Prop := ∀ T, f T = 0 ∨ f T = 1

def full (f : Fn X) : Matrix (Cube X) (Cube X) ℝ :=
  Matrix.of fun T U => f (T ∩ U)

def zeta (X : Type) [DecidableEq X] : Matrix (Cube X) (Cube X) ℝ :=
  Matrix.of fun T M => if M ⊆ T then 1 else 0

theorem zeta_eval (c : Fn X) (T : Cube X) :
    (zeta X *ᵥ c) T = ∑ M ∈ T.powerset, c M := by
  have e : T.powerset = univ.filter (fun M => M ⊆ T) := by ext; simp
  rw [e, sum_filter]
  simp [mulVec, dotProduct, zeta]

/-- Uniqueness by increasing support, valid also at the empty subset. -/
theorem zeta_injective : Function.Injective (zeta X).mulVec := by
  intro c d h
  funext T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have a := congrFun h T
    rw [zeta_eval, zeta_eval] at a
    have ht : T ∈ T.powerset := mem_powerset.mpr (Subset.refl T)
    rw [← sum_erase_add _ _ ht, ← sum_erase_add T.powerset d ht] at a
    have e : ∑ M ∈ T.powerset.erase T, c M = ∑ M ∈ T.powerset.erase T, d M := by
      apply sum_congr rfl
      intro M hM
      obtain ⟨ne,sub⟩ := mem_erase.mp hM
      exact ih M (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub, ne⟩)
    rw [e] at a
    exact add_left_cancel a

theorem zeta_unit : IsUnit (zeta X).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp zeta_injective)

def coeff (f : Fn X) : Fn X := (zeta X)⁻¹ *ᵥ f

theorem expand (f : Fn X) : zeta X *ᵥ coeff f = f := by
  rw [coeff, mulVec_mulVec, mul_nonsing_inv _ zeta_unit, one_mulVec]

theorem coefficient_unique (f c : Fn X) (h : ∀ T, ∑ M ∈ T.powerset, c M = f T) :
    coeff f = c := by
  apply zeta_injective
  rw [expand]
  exact funext fun T => (zeta_eval c T).trans (h T) |>.symm

def terms (f : Fn X) : Finset (Cube X) := univ.filter fun M => coeff f M ≠ 0
def sparsity (f : Fn X) := (terms f).card
def pats (f : Fn X) := patterns (terms f) id
def count (f : Fn X) := (pats f).card

@[simp] theorem mem_terms (f : Fn X) (M : Cube X) :
    M ∈ terms f ↔ coeff f M ≠ 0 := by simp [terms]

@[simp] theorem coeff_empty (f : Fn X) : coeff f ∅ = f ∅ := by
  have e := congrFun (expand f) ∅
  simpa [zeta_eval] using e

theorem eval (f : Fn X) (T : Cube X) :
    ∑ M ∈ trace (terms f) id T, coeff f M = f T := by
  have h : T.powerset.filter (fun M => coeff f M ≠ 0) = trace (terms f) id T := by
    ext; simp [MobiusPattern.trace, and_comm]
  rw [← h, sum_filter_of_ne (by tauto), ← zeta_eval, expand]

theorem clean {f : Fn X} (hf : Boolean f) : MeetBound.Clean (terms f) (pats f) :=
  MobiusPattern.legal _ _ (coeff f) (fun M h => (mem_terms _ _).mp h)
    (fun T => by rw [eval]; exact hf T)

theorem upper {f : Fn X} (hf : Boolean f) : count f < MeetCap.G (sparsity f) :=
  (clean hf).bound

/-- Equation (8). -/
theorem factorization (f : Fn X) :
    full f = zeta X * diagonal (coeff f) * (zeta X)ᵀ := by
  ext T U
  change f (T ∩ U) = _
  rw [← congrFun (expand f) (T ∩ U), zeta_eval, Matrix.mul_apply]
  have e : (T ∩ U).powerset = univ.filter (fun M => M ⊆ T ∩ U) := by ext; simp
  rw [e, sum_filter]
  apply sum_congr rfl
  intro M _
  rw [mul_diagonal, transpose_apply]
  by_cases a : M ⊆ T <;> by_cases b : M ⊆ U <;>
    simp [zeta, subset_inter_iff, a, b]

/-- Lemma 5.1, real matrix rank, including the zero function. -/
theorem rank_eq (f : Fn X) : (full f).rank = sparsity f := by
  have ht : IsUnit ((zeta X)ᵀ).det := by rw [det_transpose]; exact zeta_unit
  rw [factorization, rank_mul_eq_left_of_isUnit_det _ _ ht,
    rank_mul_eq_right_of_isUnit_det _ _ zeta_unit, rank_diagonal, Fintype.card_subtype]
  rfl

def rows (f : Fn X) := univ.image (fun T => full f T)

theorem row_count (f : Fn X) : (rows f).card = count f := by
  have h : (fun T => full f T) = PatternRows.row (terms f) id (coeff f) := by
    funext T U
    exact (eval f (T ∩ U)).symm
  rw [rows,h]
  exact PatternRows.count _ _ _ (Set.injOn_of_injective Function.injective_id)
    (fun M a => (mem_terms _ _).mp a)

end MobiusPaper
