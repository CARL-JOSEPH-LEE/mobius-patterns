module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Communication

@[expose] public section

/-! Statements in the notation of the paper. In particular the interval
lemma does not need an assumption of intersection closure. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X] [Fintype X]

open MeetBound MeetCap

/-- Lemma 3.1, independent of the closure needed for Theorem 3.2. -/
theorem interval {ι : Type} [DecidableEq ι] {S : Finset ι} {F : Family ι}
    {w : ι → ℝ} (dom : ∀ A ∈ F, A ⊆ S) (nz : ∀ i ∈ S, w i ≠ 0)
    (bin : ∀ A ∈ F, (∑ i ∈ A, w i) = 0 ∨ (∑ i ∈ A, w i) = 1) :
    NoFan F := by
  intro A ha B hb sub extend
  let u := ∑ i ∈ A, w i
  have hu : u = 0 ∨ u = 1 := bin A ha
  have flip (i : ι) (hi : i ∈ B \ A) : w i = 1 - 2*u := by
    have ne := nz i (dom _ hb (mem_sdiff.mp hi).1)
    have e := bin _ (extend i hi)
    rw [sum_insert (mem_sdiff.mp hi).2] at e
    change w i + u = 0 ∨ w i + u = 1 at e
    rcases hu with h|h <;> rcases e with a|a <;> first | linarith | exact (ne (by linarith)).elim
  have sumEq : ((B \ A).card : ℝ) * (1-2*u) + u = ∑ i ∈ B, w i := by
    rw [← nsmul_eq_mul,← sum_const,← sum_congr (rfl : B \ A = B \ A) flip]
    exact sum_sdiff sub
  have h : ((B \ A).card : ℝ) ≤ 1 := by
    rcases hu with h|h <;> rw [h] at sumEq <;> rcases bin B hb with e|e <;> linarith
  exact_mod_cast h

theorem active_inter (f : Fn X) (T U : Cube X) :
    active f (T ∩ U) = active f T ∩ active f U := by
  ext M
  simp only [mem_active, mem_inter, subset_inter_iff]
  tauto

/-- Theorem 1.1 with sparsity and patterns taken directly from the function. -/
theorem exact_maximum (s : ℕ) :
    IsGreatest {n | ∃ (Y : Type) (_ : DecidableEq Y) (_ : Fintype Y) (g : Fn Y),
      Boolean g ∧ sparsity g = s ∧ count g = n} (2^((s+1)/2) + 2^(s/2) - 1) := by
  constructor
  · obtain ⟨Y,dy,fy,g,_,h⟩ := selectors s
    refine ⟨Y,dy,fy,g,h.boolean,h.size,?_⟩
    change count g = G s - 1
    rw [← h.patterns,Nat.add_sub_cancel]
  · rintro _ ⟨Y,dy,fy,g,hb,rfl,rfl⟩
    exact Nat.le_sub_one_of_lt (upper hb)

/-- The coefficient and message descriptions refer to the same matrix. -/
theorem rank_rows_cost (f : Fn X) : (full f).rank = sparsity f ∧
    (rows f).card = count f ∧ IsLeast {n | OneWay f n} (Nat.clog 2 (count f)) :=
  ⟨rank_eq f,row_count f,cost_exact f⟩

/-- Four nonzero terms give exactly seven patterns in the two-switch example. -/
theorem four_terms :
    let f := step (step (0 : Fn Empty))
    sparsity f = 4 ∧ count f = 7 ∧ ∀ (Y : Type) [DecidableEq Y] [Fintype Y] (g : Fn Y),
      Boolean g → sparsity g = 4 → count g ≤ 7 := by
  have h := zero_opt.next.next
  refine ⟨h.size,?_,?_⟩
  · have eq : count (step (step (0 : Fn Empty))) + 1 = 8 := h.patterns
    omega
  · intro Y dy fy g hb hs
    have hg := upper hb
    rw [hs,show G 4 = 8 by rfl] at hg
    omega

/-- Two inputs give exactly the same row iff they activate the same terms. -/
theorem row_iff (f : Fn X) (T U : Cube X) :
    full f T = full f U ↔ active f T = active f U := by
  let S := terms f
  have eq (V : Cube X) : full f V = PatternRows.row S id (coeff f) V := by
    funext W
    exact (eval f (V ∩ W)).symm
  rw [eq, eq]
  have inj : Set.InjOn id (↑S : Set (Cube X)) := Set.injOn_of_injective Function.injective_id
  have nz : ∀ M ∈ S, coeff f M ≠ 0 := fun M h => (mem_terms _ _).mp h
  constructor
  · intro h
    exact Subset.antisymm (PatternRows.recover _ _ _ inj nz h)
      (PatternRows.recover _ _ _ inj nz h.symm)
  · intro h
    change MobiusPattern.trace S id T = MobiusPattern.trace S id U at h
    rw [PatternRows.factor,PatternRows.factor,h]

/-- The real-valued form of the scaled integer bound proved in the original file. -/
theorem refined {ι : Type} [DecidableEq ι] {S : Finset ι} {F : Family ι} {t : ℕ}
    (h : Clean S F) (ht : 1 ≤ t) (hs : (simple S F).card ≤ t) :
    (F.card : ℝ) ≤ (G S.card : ℝ) - (a S.card : ℝ) / 2^t ∧
    F.card + 2^((S.card+1)/2-t) ≤ G S.card := by
  refine ⟨?_,h.tight ht hs⟩
  have z := h.estimate ht hs
  unfold OK at z
  have zr : (2:ℝ)^t * F.card + a S.card ≤ 2^t * (G S.card : ℝ) := by exact_mod_cast z
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

/-- Uniform bounds implying log₂(maximum) = s/2 + O(1). -/
theorem exponential_window (s : ℕ) :
    2^(s/2) ≤ G s - 1 ∧ G s - 1 < 2^(s/2+2) := by
  unfold G a b
  have lo : 1 ≤ (2 : ℕ)^((s+1)/2) := Nat.one_le_pow _ _ (by decide)
  have hi : (2 : ℕ)^((s+1)/2) ≤ 2^(s/2+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hi
  rw [pow_succ,pow_succ]
  omega

end MobiusPaper
