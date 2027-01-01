module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Rank

@[expose] public section

/-! A fresh variable is the new element of an option type. Coefficients
are recovered by uniqueness of the expansion, not stipulated. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X]

def put (b : Bool) (T : Cube X) : Cube (Option X) :=
  if b then insertNone T else T.map Function.Embedding.some

def bit (t : Cube (Option X)) := decide (none ∈ t)

@[simp] theorem bit_put (b : Bool) (T : Cube X) : bit (put b T) = b := by
  cases b <;> simp [put, bit]

omit [DecidableEq X] in
@[simp] theorem erase_put (b : Bool) (T : Cube X) : eraseNone (put b T) = T := by
  cases b <;> ext <;> simp [put]

@[simp] theorem put_eta (T : Cube (Option X)) : put (bit T) (eraseNone T) = T := by
  ext x
  cases x <;> simp [put, bit] <;> split <;> simp_all

theorem unpack (T : Cube (Option X)) : ∃ b M, put b M = T :=
  ⟨bit T, eraseNone T, put_eta T⟩

@[simp] theorem put_inj {b c : Bool} {T U : Cube X} :
    put b T = put c U ↔ b = c ∧ T = U := by
  constructor
  · intro e
    exact ⟨by simpa using congrArg bit e, by simpa using congrArg (fun t => eraseNone t) e⟩
  · rintro ⟨rfl,rfl⟩; rfl

omit [DecidableEq X] in
@[simp] theorem put_sub (b c : Bool) (M T : Cube X) :
    put b M ⊆ put c T ↔ (b = true → c = true) ∧ M ⊆ T := by
  cases b <;> cases c <;> simp [Finset.subset_iff, put, Option.forall]

@[simp] theorem put_inter (b c : Bool) (M T : Cube X) :
    put b M ∩ put c T = put (b && c) (M ∩ T) := by
  ext x
  cases x <;> cases b <;> cases c <;> simp [put]

variable [Fintype X]

theorem split_sum {R : Type} [AddCommMonoid R] (F : Cube (Option X) → R) :
    ∑ t, F t = (∑ M, F (put true M)) + ∑ M, F (put false M) := by
  let e : Bool × Cube X ≃ Cube (Option X) :=
    ⟨fun p => put p.1 p.2, fun T => (bit T, eraseNone T), by intro p; simp, put_eta⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

theorem coeff_sum (f : Fn X) (T : Cube X) :
    ∑ M, (if M ⊆ T then coeff f M else 0) = f T := by
  have h := congrFun (expand f) T
  simpa [Matrix.mulVec, dotProduct, zeta] using h

@[simp] theorem coeff_zero (T : Cube X) : coeff 0 T = 0 := by
  rw [coefficient_unique 0 0 (by simp)]
  rfl

@[simp] theorem coeff_one (T : Cube X) :
    coeff 1 T = if T = ∅ then 1 else 0 := by
  rw [coefficient_unique 1 (fun M => if M = ∅ then 1 else 0) (by simp)]

def mux (f g : Fn X) : Fn (Option X) :=
  fun t => if bit t then g (eraseNone t) else f (eraseNone t)

omit [Fintype X] in
@[simp] theorem mux_put (f g : Fn X) (b : Bool) (T : Cube X) :
    mux f g (put b T) = if b then g T else f T := by simp [mux]

theorem coeff_mux (f g : Fn X) (b : Bool) (M : Cube X) :
    coeff (mux f g) (put b M) = if b then coeff g M - coeff f M else coeff f M := by
  let c : Fn (Option X) := fun t =>
    if bit t then coeff g (eraseNone t) - coeff f (eraseNone t) else coeff f (eraseNone t)
  suffices coeff (mux f g) = c by simp [this, c]
  apply coefficient_unique
  intro t
  obtain ⟨a,T,rfl⟩ := unpack t
  have e : (put a T).powerset = univ.filter (fun M => M ⊆ put a T) := by ext; simp
  rw [e, sum_filter, split_sum]
  have dif (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x-y else 0) = (if p then x else 0) - (if p then y else 0) := by split <;> simp
  cases a <;> simp [c, dif, sum_sub_distrib, coeff_sum]

end MobiusPaper
