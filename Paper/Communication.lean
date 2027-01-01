module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Extremizers

@[expose] public section

/-! Section 5. Fixed-length binary messages, with explicit encoders and decoders. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X] [Fintype X]

abbrev Word (n : ℕ) := Fin n → Bool

theorem word_card (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word]

def OneWay (f : Fn X) (n : ℕ) : Prop :=
  ∃ (send : Cube X → Word n) (read : Word n → Fn X),
    ∀ T U, read (send T) U = f (T ∩ U)

theorem one_way_iff (f : Fn X) (n : ℕ) : OneWay f n ↔ count f ≤ 2^n := by
  rw [← row_count, ← word_card]
  constructor
  · rintro ⟨send,read,h⟩
    have incl : rows f ⊆ univ.image read := by
      intro r hr
      obtain ⟨T,_,rfl⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨send T,mem_univ _,funext (h T)⟩
    exact (card_le_card incl).trans (card_image_le.trans_eq (card_univ))
  · intro h
    let row : Cube X → ↥(rows f) := fun T => ⟨full f T,mem_image.mpr ⟨T,mem_univ _,rfl⟩⟩
    have : Nonempty ↥(rows f) := ⟨row ∅⟩
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(rows f) ≤ Fintype.card (Word n) by rwa [Fintype.card_coe])
    refine ⟨fun T => enc (row T),fun w => (Function.invFun enc w).val,fun T U => ?_⟩
    dsimp only
    rw [Function.leftInverse_invFun enc.injective (row T)]
    rfl

def cost (f : Fn X) := Nat.clog 2 (count f)

theorem cost_exact (f : Fn X) : IsLeast {n | OneWay f n} (cost f) := by
  simp only [IsLeast, Set.mem_ofPred_eq, mem_lowerBounds, one_way_iff, cost]
  exact ⟨Nat.le_pow_clog (by decide) _,fun _ h => (Nat.clog_le_iff_le_pow (by decide)).mpr h⟩

def rankCost (r : ℕ) := if r ≤ 1 then r else (r+1)/2+1

theorem log_cap (r : ℕ) : Nat.clog 2 (MeetCap.G r - 1) = rankCost r := by
  by_cases h : r ≤ 1
  · interval_cases r <;> decide
  rw [rankCost, ite_eq_right h]
  obtain ⟨l,u⟩ := PatternRows.dyadic r (by omega)
  exact le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr u)
    ((Nat.lt_clog_iff_pow_lt (by decide)).mpr l)

theorem cost_maximum (r : ℕ) :
    IsGreatest {n | ∃ (Y : Type) (_ : DecidableEq Y) (_ : Fintype Y) (f : Fn Y),
      Boolean f ∧ (full f).rank = r ∧ cost f = n} (rankCost r) := by
  constructor
  · obtain ⟨Y,dy,fy,f,_,h⟩ := selectors r
    refine ⟨Y,dy,fy,f,h.boolean,(rank_eq _).trans h.size,?_⟩
    rw [← log_cap,← h.patterns, Nat.add_sub_cancel,cost]
  · rintro _ ⟨Y,dy,fy,f,hb,hr,rfl⟩
    rw [rank_eq] at hr
    rw [← log_cap,← hr]
    exact Nat.clog_mono_right _ (Nat.le_sub_one_of_lt (upper hb))

theorem even_cost {k : ℕ} {f : Fn X} (h : Optimal (2*k) f) (hk : 1 ≤ k) :
    cost f = k+1 := by
  have e : count f = MeetCap.G (2*k) - 1 := by rw [← h.patterns,Nat.add_sub_cancel]
  rw [cost,e,log_cap,rankCost,ite_eq_right (by omega)]
  omega

end MobiusPaper
