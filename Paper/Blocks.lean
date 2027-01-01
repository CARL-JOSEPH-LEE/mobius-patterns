module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Reduction
public import Paper.Minimal

@[expose] public section

/-! The Haemers–Peeters block recurrence on the actual reduced matrix.
The indices are two copies of R, then a data row, then a terminal row. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X]

open Matrix

variable {R : Type} {f : Fn X} {ρ : R → Cube X}

abbrev Index (R : Type) := Option (Option (Bool × R))
abbrev copyRow (v : Bool) (i : R) : Index R := some (some (v,i))

def liftRep (ρ : R → Cube X) : Index R → Cube (Next X)
  | some (some (v,i)) => pack true v (ρ i)
  | none => pack false true ∅
  | some none => pack true true ∅

def blockEntry (B : Matrix R R ℝ) : Index R → Index R → ℝ
  | some (some (_,i)), some (some (_,j)) => B i j
  | some (some (v,_)), none | none, some (some (v,_)) => if v then 1 else 0
  | none, none | none, some none | some none, none => 1
  | _,_ => 0

theorem at_empty (h : f ∅ = 0) : full f ∅ = 0 := by
  funext U
  simp [full,h]

theorem entry (f : Fn X) (z v w u : Bool) (T U : Cube X) :
    full (step f) (pack z v T) (pack w u U) =
    if z && w then full f T U else if v && u then 1 else 0 := by
  change step f (put z (put v T) ∩ put w (put u U)) = _
  rw [put_inter, put_inter]
  exact step_eval f _ _ _

theorem blocks (hz : f ∅ = 0) (ρ : R → Cube X) :
    reduced (step f) (liftRep ρ) = Matrix.of (blockEntry (reduced f ρ)) := by
  ext i j
  rcases i with _ | (_ | ⟨a,i⟩) <;> rcases j with _ | (_ | ⟨b,j⟩) <;>
    simp only [reduced,submatrix_apply,Matrix.of_apply,liftRep,blockEntry,entry] <;>
    simp [full,hz]

def readOld (r : Fn (Next X)) : Fn X := fun U => r (pack true false U)

theorem read_old (f : Fn X) (z v : Bool) (T : Cube X) :
    readOld (full (step f) (pack z v T)) = if z then full f T else 0 := by
  funext U
  cases z <;> simp [readOld,entry]

theorem first_test (f : Fn X) (z v : Bool) (T : Cube X) :
    full (step f) (pack z v T) (pack false true ∅) = if v then 1 else 0 := by
  simp [entry]

theorem Reps.lift (h : Reps f ρ) (hz : f ∅ = 0) : Reps (step f) (liftRep ρ) := by
  have ee := at_empty hz
  constructor
  · intro i he
    have first := congrFun he (pack false true ∅)
    have old := congrArg readOld he
    have zero : readOld (0 : Fn (Next X)) = 0 := rfl
    rcases i with _ | (_ | ⟨v,i⟩) <;>
      simp [liftRep,first_test,read_old,zero,h.nz] at first old
  · intro i j eq
    have first := congrFun eq (pack false true ∅)
    have second := congrFun eq (pack true true ∅)
    have old := congrArg readOld eq
    rcases i with _ | (_ | ⟨v,i⟩) <;> rcases j with _ | (_ | ⟨w,j⟩) <;>
      simp [liftRep,read_old,ee,h.nz,Ne.symm (h.nz _)] at old <;> try rfl
    · simp [liftRep,entry,ee] at second
    · simp [liftRep,entry,ee] at second
    · have ij := h.inj old
      have vw : v = w := by cases v <;> cases w <;> simp_all [liftRep,first_test]
      rw [ij,vw]
  · intro t
    obtain ⟨z,v,T,rfl⟩ := unpack₂ t
    cases z
    · cases v
      · left
        funext u
        obtain ⟨w,b,U,rfl⟩ := unpack₂ u
        simp [entry]
      · right
        refine ⟨none,?_⟩
        funext u
        obtain ⟨w,b,U,rfl⟩ := unpack₂ u
        simp [liftRep,entry]
    · rcases h.cover T with a | ⟨i,a⟩
      · cases v
        · left
          funext u
          obtain ⟨w,b,U,rfl⟩ := unpack₂ u
          simp [entry,a]
        · right
          refine ⟨some none,?_⟩
          funext u
          obtain ⟨w,b,U,rfl⟩ := unpack₂ u
          simp [liftRep,entry,a,ee]
      · right
        refine ⟨copyRow v i,?_⟩
        funext u
        obtain ⟨w,b,U,rfl⟩ := unpack₂ u
        simp [liftRep,entry,a]

/-- The data row and the terminal row, in the order given by the paper. -/
theorem even_seed :
    ∃ ρ : Index Empty → Cube (Next Empty), Reps (step 0) ρ ∧
      reduced (step 0) ρ = Matrix.of (fun i j =>
        if i = some none ∧ j = some none then 0 else 1) := by
  let r : Empty → Cube Empty := Empty.elim
  have h : Reps (0 : Fn Empty) r := by
    exact ⟨fun i => Empty.elim i,fun {i} => Empty.elim i,fun _ => .inl rfl⟩
  refine ⟨liftRep r,h.lift rfl,?_⟩
  rw [blocks (f := (0 : Fn Empty)) rfl]
  ext i j
  rcases i with _ | (_ | ⟨_,i⟩) <;> rcases j with _ | (_ | ⟨_,j⟩) <;>
    first | contradiction | simp [blockEntry]

theorem odd_seed :
    ∃ ρ : Unit → Cube (Option Empty), Reps (gate 0) ρ ∧
      reduced (gate 0) ρ = Matrix.of (fun _ _ => 1) := by
  let r : Unit → Cube (Option Empty) := fun _ => put true ∅
  have h : reduced (gate 0) r = Matrix.of (fun _ _ => 1) := by
    ext i j
    simp [reduced,full,r,gate]
  refine ⟨r,⟨?_,fun {_ _} _ => Subsingleton.elim _ _,?_⟩,h⟩
  · intro i z
    have := congrFun z (r i)
    simp [r,full,gate] at this
  · intro t
    obtain ⟨b,T,rfl⟩ := unpack t
    cases b
    · left
      funext u
      obtain ⟨c,U,rfl⟩ := unpack u
      simp [full,gate]
    · right
      exact ⟨(),by rw [show T = ∅ from Subsingleton.elim _ _]⟩

theorem block_realization [Fintype X] (hz : f ∅ = 0) :
    ∃ ρ : Index (RowType f) → Cube (Next X), Reps (step f) ρ ∧
      reduced (step f) ρ = Matrix.of (blockEntry (reduced f (representative f))) ∧
      (reduced (step f) ρ).rank = sparsity f + 2 := by
  have h := (representatives f).lift hz
  exact ⟨_,h,blocks hz _,h.rank.trans (step_sparsity f)⟩

end MobiusPaper
