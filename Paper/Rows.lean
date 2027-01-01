module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.LogRank.MobiusPatternMaximum

@[expose] public section

/-! Distinct rows of a full AND matrix. The separation argument uses only
injectivity of the monomials and nonvanishing of their coefficients. -/

namespace PatternRows

open Finset MobiusPattern
variable {I X : Type} [DecidableEq I] [DecidableEq X]
  (S : Finset I) (m : I → Finset X) (w : I → ℝ)

def readout (A : Finset I) (U : Finset X) : ℝ :=
  ∑ i ∈ trace A m U, w i

def row (T U : Finset X) : ℝ :=
  ∑ i ∈ trace S m (T ∩ U), w i

omit [DecidableEq I] in
theorem factor (T : Finset X) :
    row S m w T = readout m w (trace S m T) := by
  funext U
  have h : trace S m (T ∩ U) = trace (trace S m T) m U := by
    ext i
    simp only [trace, mem_filter, subset_inter_iff, and_assoc]
  unfold row readout
  rw [h]

/-- A least distinguishing monomial singles out one nonzero summand. -/
theorem recover (hi : Set.InjOn m (↑S : Set I)) (nz : ∀ i ∈ S, w i ≠ 0)
    {T U : Finset X} (h : row S m w T = row S m w U) :
    trace S m T ⊆ trace S m U := by
  by_contra hn
  obtain ⟨i,hiD,hmin⟩ := Finset.exists_min_image
    (trace S m T \ trace S m U) (fun i => (m i).card)
    (Finset.sdiff_nonempty.mpr hn)
  obtain ⟨hit, hiu⟩ := mem_sdiff.mp hiD
  obtain ⟨his, hsub⟩ := mem_filter.mp hit
  have ne : i ∉ trace S m (U ∩ m i) := by
    intro hi'
    exact hiu (mem_filter.mpr ⟨his, (mem_filter.mp hi').2.trans inter_subset_left⟩)
  have split : trace S m (T ∩ m i) = insert i (trace S m (U ∩ m i)) := by
    ext j
    rw [mem_insert]
    constructor
    · intro hj
      by_cases e : j = i
      · exact Or.inl e
      right
      obtain ⟨js,jsub⟩ := mem_filter.mp hj
      obtain ⟨jt,ji⟩ := subset_inter_iff.mp jsub
      have ju : j ∈ trace S m U := by
        by_contra hu
        have hle := hmin j (mem_sdiff.mpr ⟨mem_filter.mpr ⟨js,jt⟩,hu⟩)
        exact e (hi js his (Finset.eq_of_subset_of_card_le ji hle))
      exact mem_filter.mpr ⟨js,subset_inter (mem_filter.mp ju).2 ji⟩
    · rintro (rfl | hj)
      · exact mem_filter.mpr ⟨his,subset_inter hsub (Subset.refl _)⟩
      obtain ⟨js,jsu⟩ := mem_filter.mp hj
      have ji := jsu.trans inter_subset_right
      exact mem_filter.mpr ⟨js,subset_inter (ji.trans hsub) ji⟩
  have eq := congrFun h (m i)
  unfold row at eq
  rw [split, sum_insert ne] at eq
  exact nz i his (add_right_cancel (eq.trans (zero_add _).symm))

open scoped Classical in
theorem count [Fintype X] (hi : Set.InjOn m (↑S : Set I)) (nz : ∀ i ∈ S, w i ≠ 0) :
    (univ.image (row S m w)).card = (patterns S m).card := by
  classical
  have eq : row S m w = readout m w ∘ trace S m := funext (factor S m w)
  rw [eq, ← image_image]
  apply card_image_iff.mpr
  intro a ha b hb hab
  obtain ⟨T,_,rfl⟩ := mem_image.mp ha
  obtain ⟨U,_,rfl⟩ := mem_image.mp hb
  rw [← factor S m w, ← factor S m w] at hab
  exact Subset.antisymm (recover S m w hi nz hab) (recover S m w hi nz hab.symm)

/-- For s ≥ 2, the pattern maximum lies strictly above 2^ceil(s/2)
and fits in twice that many messages. -/
theorem dyadic (s : ℕ) (hs : 2 ≤ s) :
    2 ^ ((s+1)/2) < MeetCap.G s - 1 ∧
    MeetCap.G s - 1 ≤ 2 ^ ((s+1)/2 + 1) := by
  unfold MeetCap.G MeetCap.a MeetCap.b
  have h : 2 ^ (1 : ℕ) ≤ (2 : ℕ) ^ (s/2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h' : (2 : ℕ) ^ (s/2) ≤ 2 ^ ((s+1)/2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ]
  omega

end PatternRows
