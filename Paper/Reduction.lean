module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Rank

@[expose] public section

/-! Section 6. Keeping one representative of each nonzero row, with the
same columns, preserves the rank and keeps the remaining rows distinct. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X]

open Matrix

variable {R : Type} {f : Fn X} {ρ : R → Cube X}

structure Reps (f : Fn X) (ρ : R → Cube X) : Prop where
  nz : ∀ i, full f (ρ i) ≠ 0
  inj : Function.Injective (fun i => full f (ρ i))
  cover : ∀ T, full f T = 0 ∨ ∃ i, full f T = full f (ρ i)

def reduced (f : Fn X) (ρ : R → Cube X) := (full f).submatrix ρ ρ

theorem symm_entry (f : Fn X) (T U : Cube X) : full f T U = full f U T := by
  simp [full,inter_comm]

theorem Reps.ext {T U : Cube X} (h : Reps f ρ) (a : ∀ i, full f T (ρ i) = full f U (ρ i)) :
    full f T = full f U := by
  funext V
  rw [symm_entry f T V,symm_entry f U V]
  rcases h.cover V with z | ⟨i,e⟩
  · rw [z]; rfl
  · rw [e,symm_entry f (ρ i) T,symm_entry f (ρ i) U,a]

theorem Reps.distinct (h : Reps f ρ) : Function.Injective (reduced f ρ) := by
  intro i j e
  exact h.inj (h.ext (fun l => congrFun e l))

theorem Reps.nonzero (h : Reps f ρ) (i : R) : reduced f ρ i ≠ 0 := by
  intro e
  apply h.nz i
  funext V
  rw [symm_entry]
  rcases h.cover V with z | ⟨j,a⟩
  · rw [z]; rfl
  · rw [a,symm_entry]
    exact congrFun e j

variable [Fintype X]

/-- Canonical index type, without an arbitrary ordering on the input bits. -/
abbrev RowType (f : Fn X) := ↥((rows f).erase 0)

theorem representative_exists (f : Fn X) (i : RowType f) : ∃ T, full f T = i.val := by
  obtain ⟨T,_,e⟩ := mem_image.mp (mem_erase.mp i.property).2
  exact ⟨T,e⟩

def representative (f : Fn X) (i : RowType f) := (representative_exists f i).choose

theorem representatives (f : Fn X) : Reps f (representative f) := by
  have e (i : RowType f) : full f (representative f i) = i.val :=
    (representative_exists f i).choose_spec
  constructor
  · intro i
    rw [e]
    exact (mem_erase.mp i.property).1
  · intro i j h
    exact Subtype.ext ((e i).symm.trans (h.trans (e j)))
  · intro T
    by_cases a : full f T = 0
    · exact .inl a
    · let i : RowType f := ⟨full f T,mem_erase.mpr ⟨a,mem_image.mpr ⟨T,mem_univ _,rfl⟩⟩⟩
      exact .inr ⟨i,(e i).symm⟩

variable [Fintype R]

/-- P duplicates rows and restores the zero rows. The same P restores
columns, since the original communication matrix is symmetric. -/
theorem Reps.restore (h : Reps f ρ) :
    ∃ P : Matrix (Cube X) R ℝ, full f = P * reduced f ρ * Pᵀ := by
  let P : Matrix (Cube X) R ℝ :=
    Matrix.of fun T i => if full f T = full f (ρ i) then 1 else 0
  have restore (T U : Cube X) : ∑ i, P T i * full f (ρ i) U = full f T U := by
    rcases h.cover T with z | ⟨j,a⟩
    · simp [P,z,Ne.symm (h.nz _)]
    · rw [sum_eq_single j]
      · simp [P,a]
      · intro i _ ne
        have no : ¬full f T = full f (ρ i) := fun e => ne (h.inj (e.symm.trans a))
        simp [P,no]
      · simp
  refine ⟨P,?_⟩
  have liftRow (T : Cube X) (i : R) : (P * reduced f ρ) T i = full f T (ρ i) := by
    rw [Matrix.mul_apply]
    exact restore T (ρ i)
  ext T U
  rw [Matrix.mul_apply,symm_entry,← restore U T]
  apply sum_congr rfl
  intro i _
  rw [liftRow,transpose_apply,mul_comm,symm_entry f T (ρ i)]

theorem Reps.rank (h : Reps f ρ) : (reduced f ρ).rank = sparsity f := by
  rw [← rank_eq]
  apply le_antisymm (rank_submatrix_le _ _ _)
  obtain ⟨P,e⟩ := h.restore
  conv_lhs => rw [e]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end MobiusPaper
