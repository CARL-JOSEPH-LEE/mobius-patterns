module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Minimal
public import Paper.Refutation

@[expose] public section

/-! Explicit extremizers on exactly s variables. The recursion produces
signed coefficients and the fewest possible singletons for s ≥ 3. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X] [Fintype X]

open MeetCap

structure Optimal (s : ℕ) (f : Fn X) : Prop where
  boolean : Boolean f
  vanish : f ∅ = 0
  size : sparsity f = s
  patterns : count f + 1 = G s
  minimalCount : (singles f).card = (s+1)/2
  signed : ∀ M ∈ terms f, coeff f M = 1 ∨ coeff f M = -1

theorem zero_opt : Optimal 0 (0 : Fn Empty) := by
  have h : terms (0 : Fn Empty) = ∅ := by ext; simp
  refine ⟨fun _ => .inl rfl,rfl,by simp [sparsity,h],?_,?_,by simp [h]⟩
  · simp [count,pats,h,MobiusPattern.patterns,MobiusPattern.trace,G,a,b]
  · simp [singles,MeetBound.simple,h]

theorem one_opt : Optimal 1 (gate (0 : Fn Empty)) := by
  have z := zero_opt
  refine ⟨gate_boolean z.boolean,rfl,?_,?_,?_,?_⟩
  · rw [gate_sparsity z.vanish,z.size]
  · rw [gate_count z.vanish,z.patterns]; rfl
  · rw [gate_singles z.vanish,card_singleton]
  · intro M hm
    obtain ⟨p,T,rfl⟩ := unpack M
    rw [mem_terms,gate_coeff] at hm
    rw [gate_coeff]
    cases p <;> by_cases t : T = ∅ <;> simp_all

theorem grow (n : ℕ) : G (n+2) = 2 * G n := by
  unfold G a b
  rw [show (n+2+1)/2=(n+1)/2+1 by omega,show (n+2)/2=n/2+1 by omega,pow_succ,pow_succ]
  ring

theorem Optimal.next {s : ℕ} {f : Fn X} (h : Optimal s f) : Optimal (s+2) (step f) := by
  refine ⟨step_boolean h.boolean,step_empty f,?_,?_,?_,?_⟩
  · rw [step_sparsity,h.size]
  · rw [step_count h.vanish,grow,← h.patterns]; omega
  · rw [step_single_count,h.minimalCount]; omega
  · intro M hm
    obtain ⟨z,v,T,rfl⟩ := unpack₂ M
    rw [mem_terms,step_coeff] at hm
    rw [step_coeff]
    cases z <;> cases v <;> simp at hm ⊢
    · split <;> simp_all
    · exact h.signed T ((mem_terms _ _).mpr hm)
    · split <;> simp_all

theorem selectors (s : ℕ) :
    ∃ (Y : Type) (_ : DecidableEq Y) (_ : Fintype Y) (f : Fn Y),
      Fintype.card Y = s ∧ Optimal s f := by
  induction s using Nat.twoStepInduction with
  | zero => exact ⟨Empty,inferInstance,inferInstance,0,by simp,zero_opt⟩
  | one => exact ⟨Option Empty,inferInstance,inferInstance,_,by simp,one_opt⟩
  | more s h _ =>
    obtain ⟨Y,dy,fy,f,n,hf⟩ := h
    exact ⟨Next Y,inferInstance,inferInstance,step f,by simp [Next,n],hf.next⟩

theorem even_count {k : ℕ} {f : Fn X} (h : Optimal (2*k) f) :
    count f + 1 = 2^(k+1) := by
  rw [h.patterns,G,a,b,show (2*k+1)/2=k by omega,show 2*k/2=k by omega,pow_succ]
  omega

theorem odd_count {k : ℕ} {f : Fn X} (h : Optimal (2*k+1) f) :
    count f + 1 = 3*2^k := by
  rw [h.patterns,G,a,b,show (2*k+1+1)/2=k+1 by omega,show (2*k+1)/2=k by omega,pow_succ]
  omega

/-- Both inequalities of Theorem 3.2 are equalities for t = 1. -/
theorem sharp_one (n : ℕ) :
    ∃ (Y : Type) (_ : DecidableEq Y) (_ : Fintype Y) (g : Fn Y),
    Boolean g ∧ sparsity g = n+1 ∧ (singles g).card = 1 ∧ count g = G n ∧
    2 * count g + a (n+1) = 2 * G (n+1) ∧ count g + 2 ^ ((n+2)/2 - 1) = G (n+1) := by
  obtain ⟨Y,dy,fy,f,_,h⟩ := selectors n
  refine ⟨Option Y,inferInstance,inferInstance,gate f,gate_boolean h.boolean,?_,?_,?_,?_⟩
  · rw [gate_sparsity h.vanish,h.size]
  · rw [gate_singles h.vanish,card_singleton]
  · rw [gate_count h.vanish,h.patterns]
  · rw [gate_count h.vanish,h.patterns]
    unfold G a b
    rw [show (n+1+1)/2=n/2+1 by omega,Nat.add_sub_cancel,pow_succ]
    omega

/-- Corollary 2.2 with the parity condition in the statement. -/
theorem even_refutation (C δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ (k : ℕ) (Y : Type) (_ : DecidableEq Y) (_ : Fintype Y) (f : Fn Y),
      N ≤ 2*k ∧ Optimal (2*k) f ∧
      (2 : ℝ) ^ (C * (((2*k : ℕ) : ℝ) ^ (1-δ))) < (count f : ℝ) := by
  obtain ⟨k,hn,hk⟩ := PatternApplication.large_even C δ hδ N
  obtain ⟨Y,dy,fy,f,_,h⟩ := selectors (2*k)
  refine ⟨k,Y,dy,fy,f,hn,h,?_⟩
  refine lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk) ?_
  rw [Real.rpow_natCast]
  have he := even_count h
  rw [pow_succ] at he
  exact_mod_cast (show 2^k ≤ count f by omega)

end MobiusPaper
