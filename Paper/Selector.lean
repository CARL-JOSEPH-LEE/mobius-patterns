module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Bits

@[expose] public section

/-! Section 2. The selector with fresh switch z and data bit v.
The two prefix words 00 and 11 carry the old patterns; 10 is new. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X]


abbrev Next (X : Type) := Option (Option X)
abbrev pack (z v : Bool) (T : Cube X) := put z (put v T)
def step (f : Fn X) : Fn (Next X) := mux (mux 0 1) (mux f f)

theorem unpack₂ (t : Cube (Next X)) : ∃ z v T, pack z v T = t := by
  obtain ⟨z,t,rfl⟩ := unpack t
  obtain ⟨v,T,rfl⟩ := unpack t
  exact ⟨z,v,T,rfl⟩

@[simp] theorem step_eval (f : Fn X) (z v : Bool) (T : Cube X) :
    step f (pack z v T) = if z then f T else if v then 1 else 0 := by
  simp [step,pack]

@[simp] theorem step_empty (f : Fn X) : step f ∅ = 0 := by
  exact step_eval f false false ∅

theorem step_boolean {f : Fn X} (h : Boolean f) : Boolean (step f) := by
  intro t
  obtain ⟨z,v,T,rfl⟩ := unpack₂ t
  cases z <;> cases v <;> simp [h T]

variable [Fintype X]

theorem step_coeff (f : Fn X) (z v : Bool) (M : Cube X) :
    coeff (step f) (pack z v M) =
      if v then (if M = ∅ then (if z then -1 else 1) else 0)
      else (if z then coeff f M else 0) := by
  cases z <;> cases v <;> simp [step,pack,coeff_mux]
  split <;> simp

abbrev e (X : Type) := pack false true (∅ : Cube X)
abbrev d (X : Type) := pack true true (∅ : Cube X)
abbrev shift (T : Cube X) := pack true false T

theorem step_support (f : Fn X) :
    terms (step f) = insert (e X) (insert (d X) ((terms f).image shift)) := by
  ext t
  obtain ⟨z,v,T,rfl⟩ := unpack₂ t
  cases z <;> cases v <;> simp [step_coeff, e, d, shift, pack, eq_comm]

theorem step_sparsity (f : Fn X) : sparsity (step f) = sparsity f + 2 := by
  have hi : Function.Injective (shift (X := X)) := by
    intro a b h; simpa [shift,pack] using h
  unfold sparsity
  rw [step_support,card_insert_of_notMem,card_insert_of_notMem,card_image_of_injective _ hi]
  all_goals simp [e,d,shift,pack]

def active (f : Fn X) (T : Cube X) := MobiusPattern.trace (terms f) id T

@[simp] theorem mem_active (f : Fn X) (T M : Cube X) :
    M ∈ active f T ↔ coeff f M ≠ 0 ∧ M ⊆ T := by
  simp [active, MobiusPattern.trace]

theorem active_empty {f : Fn X} (h : f ∅ = 0) : active f ∅ = ∅ := by
  ext M; by_cases a : M = ∅ <;> simp [a,h]

def prefixWord (p : Bool × Finset (Cube X)) :=
  if p.1 then insert (e X) (insert (d X) (p.2.image shift)) else p.2.image shift

theorem step_active (f : Fn X) (z v : Bool) (T : Cube X) :
    active (step f) (pack z v T) =
    if z then prefixWord (v, active f T) else if v then {e X} else ∅ := by
  ext t
  obtain ⟨a,b,M,rfl⟩ := unpack₂ t
  rw [mem_active, step_coeff]
  cases z <;> cases v <;> cases a <;> cases b <;>
    simp [prefixWord,e,d,shift,pack,eq_comm] <;> rintro rfl <;> simp

omit [Fintype X] in
theorem prefix_injective : Function.Injective (prefixWord (X := X)) := by
  rintro ⟨a,A⟩ ⟨b,B⟩ h
  have eq : a = b := by
    have := congrArg (fun S => e X ∈ S) h
    cases a <;> cases b <;> first | rfl | simp [prefixWord,e,d,shift,pack] at this
  subst b
  suffices A = B by rw [this]
  ext M
  have := congrArg (fun S => shift M ∈ S) h
  cases a <;> simpa [prefixWord,e,d,shift,pack] using this

omit [Fintype X] in
theorem prefix_ne (p : Bool × Finset (Cube X)) : prefixWord p ≠ {e X} := by
  rcases p with ⟨a,A⟩
  intro h
  cases a
  · have := congrArg (fun S => e X ∈ S) h
    simp [prefixWord,e,shift,pack] at this
  · have := congrArg (fun S => d X ∈ S) h
    simp [prefixWord,e,d,pack] at this

theorem mem_pats (f : Fn X) (A : Finset (Cube X)) :
    A ∈ pats f ↔ ∃ T, active f T = A := by
  simp [pats,MobiusPattern.patterns,active]

theorem step_patterns {f : Fn X} (h : f ∅ = 0) :
    pats (step f) = insert {e X} ((univ ×ˢ pats f).image prefixWord) := by
  ext A
  rw [mem_pats,mem_insert,mem_image]
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨z,v,T,rfl⟩ := unpack₂ t
    rw [step_active]
    cases z
    · cases v
      · exact .inr ⟨(false,active f ∅), mem_product.mpr
          ⟨mem_univ _,(mem_pats _ _).mpr ⟨∅,rfl⟩⟩, by simp [prefixWord,active_empty h]⟩
      · exact .inl rfl
    · exact .inr ⟨(v,active f T),mem_product.mpr
        ⟨mem_univ _,(mem_pats _ _).mpr ⟨T,rfl⟩⟩,rfl⟩
  · rintro (rfl | ⟨⟨v,A⟩,ha,rfl⟩)
    · exact ⟨pack false true ∅,step_active f false true ∅⟩
    · obtain ⟨T,rfl⟩ := (mem_pats f A).mp (mem_product.mp ha).2
      exact ⟨pack true v T,step_active f true v T⟩

theorem step_count {f : Fn X} (h : f ∅ = 0) : count (step f) = 2 * count f + 1 := by
  unfold count
  rw [step_patterns h,card_insert_of_notMem,card_image_of_injective _ prefix_injective,
    card_product,card_univ,Fintype.card_bool]
  simp [prefix_ne]

theorem selector {f : Fn X} (h : f ∅ = 0) :
    sparsity (step f) = sparsity f + 2 ∧ count (step f) = 2 * count f + 1 :=
  ⟨step_sparsity f, step_count h⟩

end MobiusPaper
