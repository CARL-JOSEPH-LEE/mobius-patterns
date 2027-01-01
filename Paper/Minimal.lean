module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Selector

@[expose] public section

/-! Section 3. Singletons, minimal supports and sharpness for one singleton. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X] [Fintype X]

def singles (f : Fn X) := MeetBound.simple (terms f) (pats f)

theorem minimal (f : Fn X) (M : Cube X) :
    M ∈ singles f ↔ M ∈ terms f ∧ ∀ N ∈ terms f, N ⊆ M → N = M := by
  rw [singles, MeetBound.simple, mem_filter, mem_pats]
  refine and_congr_right fun hm => ?_
  constructor
  · rintro ⟨T,ht⟩ N hn sub
    have ms : M ⊆ T := ((mem_active f T M).mp (by rw [ht]; simp)).2
    have hN := (mem_active f T N).mpr ⟨(mem_terms _ _).mp hn, sub.trans ms⟩
    rwa [ht, mem_singleton] at hN
  · intro h
    refine ⟨M,?_⟩
    ext N
    rw [mem_active, ← mem_terms, mem_singleton]
    exact ⟨fun a => h N a.1 a.2, by rintro rfl; exact ⟨hm, Subset.refl _⟩⟩

theorem fewest {f : Fn X} (hf : Boolean f) (hs : 3 ≤ sparsity f)
    (he : count f + 1 = MeetCap.G (sparsity f)) :
    (sparsity f + 1) / 2 ≤ (singles f).card := by
  let t := max 1 (singles f).card
  have h : count f + 2 ^ ((sparsity f + 1) / 2 - t) ≤ MeetCap.G (sparsity f) :=
    (clean hf).tight (le_max_left _ _) (le_max_right _ _)
  by_contra! bad
  have hu : 2 ^ 1 ≤ (2 : ℕ) ^ ((sparsity f + 1) / 2 - t) :=
    Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  omega

theorem step_singles (f : Fn X) :
    singles (step f) = insert (e X) ((singles f).image shift) := by
  ext M
  obtain ⟨z,v,M,rfl⟩ := unpack₂ M
  rw [minimal, step_support]
  cases z <;> cases v <;>
    simp [e, d, shift, pack, minimal]
  exact Eq.symm

theorem step_single_count (f : Fn X) :
    (singles (step f)).card = (singles f).card + 1 := by
  have hi : Function.Injective (shift (X := X)) := by
    intro a b h; simpa [shift,pack] using h
  rw [step_singles,card_insert_of_notMem,card_image_of_injective _ hi]
  simp [e,shift,pack]

def gate (f : Fn X) := mux 0 (1-f)

omit [Fintype X] in
theorem gate_boolean {f : Fn X} (h : Boolean f) : Boolean (gate f) := by
  intro t
  obtain ⟨b,T,rfl⟩ := unpack t
  rcases h T with a | a <;> cases b <;> simp [gate,a]

theorem gate_coeff (f : Fn X) (b : Bool) (T : Cube X) :
    coeff (gate f) (put b T) =
    if b then (if T = ∅ then 1 else 0) - coeff f T else 0 := by
  have lin : coeff (1-f) = coeff 1 - coeff f := by
    exact Matrix.mulVec_sub _ _ _
  simp [gate, coeff_mux, lin]

abbrev fresh (X : Type) := put true (∅ : Cube X)

theorem gate_support {f : Fn X} (h : f ∅ = 0) :
    terms (gate f) = insert (fresh X) ((terms f).image (put true)) := by
  ext t
  obtain ⟨b,T,rfl⟩ := unpack t
  rw [mem_terms, gate_coeff]
  cases b <;> by_cases a : T = ∅ <;> simp [fresh, a, h]

theorem gate_singles {f : Fn X} (h : f ∅ = 0) :
    singles (gate f) = {fresh X} := by
  ext t
  obtain ⟨b,T,rfl⟩ := unpack t
  rw [minimal,gate_support h]
  cases b <;> by_cases a : T = ∅ <;> simp [fresh,a,eq_comm]
  rintro _ x _ rfl
  simp

theorem gate_sparsity {f : Fn X} (h : f ∅ = 0) : sparsity (gate f) = sparsity f + 1 := by
  have hi : Function.Injective (put true (X := X)) := by intro a b e; simpa using e
  unfold sparsity
  rw [gate_support h,card_insert_of_notMem,card_image_of_injective _ hi]
  simp [fresh,h]

theorem gate_count {f : Fn X} (h : f ∅ = 0) : count (gate f) = count f + 1 := by
  let L : Fn X → Fn (Option X) := fun r => mux 0 (1-r)
  have hi : Function.Injective L := by
    intro r s eq
    funext T
    simpa [L] using congrFun eq (put true T)
  have hx (T : Cube X) : full (gate f) (put true T) = L (full f T) := by
    funext u
    obtain ⟨b,U,rfl⟩ := unpack u
    simp [full, gate, L]
  have hy (T : Cube X) : full (gate f) (put false T) = 0 := by
    funext u
    obtain ⟨b,U,rfl⟩ := unpack u
    simp [full, gate]
  have eq : rows (gate f) = insert 0 ((rows f).image L) := by
    rw [rows,rows,image_image]
    ext r
    simp only [mem_insert,mem_image,mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨b,T,rfl⟩ := unpack t
      cases b
      · exact .inl (hy T)
      · exact .inr ⟨T,(hx T).symm⟩
    · rintro (rfl | ⟨T,rfl⟩)
      · exact ⟨put false ∅,hy ∅⟩
      · exact ⟨put true T,hx T⟩
  rw [← row_count, ← row_count, eq,card_insert_of_notMem,card_image_of_injective _ hi]
  intro hz
  obtain ⟨r,hr,eqr⟩ := mem_image.mp hz
  obtain ⟨T,_,rfl⟩ := mem_image.mp hr
  have := congrFun eqr (fresh X)
  simp [L,fresh,full,h] at this

end MobiusPaper
