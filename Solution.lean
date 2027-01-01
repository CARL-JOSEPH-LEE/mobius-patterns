module

public import Mathlib
public import Conjectures.LogRank.MobiusPatternMaximum

@[expose] public section

namespace Registry

open scoped Classical

/-- A nonnegative integer n bounds every pattern count at sparsity s exactly
when it is at least the sum of the two adjacent half-powers of two minus one.
P T is the set of active monomial indices at input T. -/
theorem pattern_bound :
    ∀ s n : ℕ,
    (∀ (I X : Type) [DecidableEq I] [Fintype X] [DecidableEq X]
      (S : Finset I) (m : I → Finset X) (w : I → ℝ),
      let P := fun T : Finset X => S.filter (fun i => m i ⊆ T)
      let f := fun T => ∑ i ∈ P T, w i
      S.card = s → Set.InjOn m (↑S : Set I) → (∀ i ∈ S, w i ≠ 0) →
      (∀ T, f T = 0 ∨ f T = 1) →
      (Finset.univ.image P).card ≤ n) ↔
    2 ^ ((s+1)/2) + 2 ^ (s/2) ≤ n + 1 := Conjectures.LogRank.MobiusPatternMaximum

end Registry
