module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.LogRank.MobiusPatternMaximum

@[expose] public section

namespace PatternApplication

open Filter Finset

theorem large_even (C δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ k : ℕ, N ≤ 2*k ∧ C * (((2*k : ℕ) : ℝ) ^ (1-δ)) < (k : ℝ) := by
  have e := (tendsto_rpow_atTop hδ).eventually (eventually_gt_atTop (2*C))
  obtain ⟨A,hA⟩ := eventually_atTop.1 e
  obtain ⟨k,hk⟩ := exists_nat_gt (max A (N : ℝ))
  obtain ⟨a,b⟩ := max_lt_iff.mp hk
  have pos : (0 : ℝ) < k := lt_of_le_of_lt (Nat.cast_nonneg _) b
  have h : 2*C < ((2*k : ℕ) : ℝ) ^ δ := hA _ (by push_cast; linarith)
  have hn : N < k := by exact_mod_cast b
  refine ⟨k,by omega,?_⟩
  have p : (0 : ℝ) < ((2*k : ℕ) : ℝ) := by push_cast; linarith
  rw [Real.rpow_sub p,Real.rpow_one,← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos p _)]
  push_cast at h ⊢
  nlinarith [mul_lt_mul_of_pos_left h pos]

/-- A single family of exact thresholds excludes all asymptotic
power savings in the exponent, even with a fixed leading constant. -/
theorem no_power_saving (C δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ s : ℕ, N ≤ s ∧
      ∃ (I X : Type) (_ : DecidableEq I) (_ : Fintype X) (_ : DecidableEq X)
        (S : Finset I) (m : I → Finset X) (w : I → ℝ),
      let P := fun T : Finset X => S.filter (fun i => m i ⊆ T)
      let f := fun T => ∑ i ∈ P T, w i
      S.card = s ∧ Set.InjOn m (↑S : Set I) ∧ (∀ i ∈ S, w i ≠ 0) ∧
      (∀ T, f T = 0 ∨ f T = 1) ∧
      (2 : ℝ) ^ (C * ((s : ℝ) ^ (1-δ))) < ((univ.image P).card : ℝ) := by
  classical
  obtain ⟨k,hn,hk⟩ := large_even C δ hδ N
  have p : 0 < 2^k := by positivity
  refine ⟨2*k,hn,?_⟩
  by_contra bad
  have h := (Conjectures.LogRank.MobiusPatternMaximum (2*k) (2^k-1)).mp (by
    intro I X di fx dx S m w P f hs inj nz bin
    by_contra! many
    have big : 2^k ≤ (univ.image P).card := by omega
    apply bad
    refine ⟨I,X,di,fx,dx,S,m,w,hs,inj,nz,bin,?_⟩
    refine lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk) ?_
    rw [Real.rpow_natCast]
    exact_mod_cast big)
  rw [show (2*k+1)/2=k by omega,show 2*k/2=k by omega] at h
  omega

end PatternApplication
