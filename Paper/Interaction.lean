module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Communication

@[expose] public section

/-! The even selectors, indexing and a protocol with Bob speaking first.
We use zero-based positions. The sentinel k means "no zero switch" in
the first message and "output zero" in the reply. -/

open Finset
open scoped Classical
noncomputable section

namespace MobiusPaper

variable {X : Type} [DecidableEq X]

def Switches (k : ℕ) (f : Fn X) : Prop :=
  ∃ (stop : Cube X → ℕ) (data : Cube X → ℕ → Bool),
    (∀ T, stop T ≤ k) ∧
    (∀ j ≤ k, ∀ w : ℕ → Bool, ∃ T, stop T = j ∧ ∀ i < k, data T i = w i) ∧
    ∀ T U, let j := min (stop T) (stop U)
           f (T ∩ U) = if j < k ∧ data T j = true ∧ data U j = true then 1 else 0

theorem zero_switches : Switches 0 (0 : Fn Empty) := by
  refine ⟨fun _ => 0,fun _ _ => false,by simp,?_,by simp⟩
  intro j h w
  exact ⟨∅,by dsimp; omega,by simp⟩

theorem Switches.next {k : ℕ} {f : Fn X} (h : Switches k f) :
    Switches (k+1) (step f) := by
  obtain ⟨stop,data,bound,realize,rule⟩ := h
  let s (T : Cube (Next X)) :=
    if bit T then stop (eraseNone (eraseNone T)) + 1 else 0
  let v (T : Cube (Next X)) (i : ℕ) := match i with
    | 0 => bit (eraseNone T)
    | n+1 => data (eraseNone (eraseNone T)) n
  refine ⟨s,v,?_,?_,?_⟩
  · intro T
    unfold s
    split
    · exact Nat.succ_le_succ (bound _)
    · omega
  · intro j hj w
    obtain ⟨T,ht,hw⟩ := realize (j-1) (by omega) (fun i => w (i+1))
    refine ⟨pack (decide (0 < j)) (w 0) T,?_,?_⟩
    · cases j <;> simp [s,pack,ht]
    · intro i hi
      cases i with
      | zero => simp [v,pack]
      | succ n => simpa [v,pack] using hw n (by omega)
  · intro t u
    obtain ⟨z,a,T,rfl⟩ := unpack₂ t
    obtain ⟨z',b,U,rfl⟩ := unpack₂ u
    have ex : pack z a T ∩ pack z' b U = pack (z && z') (a && b) (T ∩ U) := by
      simp [pack]
    rw [ex,step_eval]
    have m : min (stop T + 1) (stop U + 1) = min (stop T) (stop U) + 1 := by omega
    cases z <;> cases z' <;> simp [s,v,pack,m,rule]

/-- Bob can request any one of Alice's data bits. -/
theorem indexing {k : ℕ} {f : Fn X} (h : Switches k f) :
    ∃ (alice : Word k → Cube X) (bob : Fin k → Cube X),
      ∀ w i, f (alice w ∩ bob i) = if w i then 1 else 0 := by
  obtain ⟨stop,data,_,realize,rule⟩ := h
  have a (w : Word k) := realize k le_rfl (fun i => if hi : i < k then w ⟨i,hi⟩ else false)
  have b (i : Fin k) := realize i i.isLt.le (fun _ => true)
  choose A ha va using a
  choose B hb vb using b
  refine ⟨A,B,fun w i => ?_⟩
  simp [rule,ha,hb,i.isLt,va w i i.isLt,vb i i i.isLt]

def TwoMessages (f : Fn X) (n : ℕ) : Prop :=
  ∃ (ask : Cube X → Word n) (reply : Cube X → Word n → Word n)
    (read : Cube X → Word n → ℝ), ∀ T U, read U (reply T (ask U)) = f (T ∩ U)

theorem two_messages {k : ℕ} {f : Fn X} (h : Switches k f) :
    TwoMessages f (Nat.clog 2 (k+1)) := by
  obtain ⟨stop,data,bound,_,rule⟩ := h
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1)) ≤ Fintype.card (Word (Nat.clog 2 (k+1))) by
      rw [Fintype.card_fin,word_card]
      exact Nat.le_pow_clog (by decide) _)
  let send (i : ℕ) : Word (Nat.clog 2 (k+1)) := enc ⟨min i k, by omega⟩
  let get (w : Word (Nat.clog 2 (k+1))) := (Function.invFun enc w).val
  have decode (i : ℕ) (hi : i ≤ k) : get (send i) = i := by
    simp [get,send,Function.leftInverse_invFun enc.injective _,min_eq_left hi]
  refine ⟨fun U => send (stop U),
    fun T w => let j := min (stop T) (get w)
               send (if j < k ∧ data T j then j else k),
    fun U w => if get w < k ∧ data U (get w) then 1 else 0,?_⟩
  intro T U
  dsimp only
  rw [decode _ (bound U),rule]
  let j := min (stop T) (stop U)
  by_cases hj : j < k ∧ data T j = true
  · simp [← show j = min (stop T) (stop U) from rfl,hj.1,hj.2,decode j hj.1.le]
  · simp only [← show j = min (stop T) (stop U) from rfl,ite_eq_right hj,decode k le_rfl]
    simp [← and_assoc,hj]

theorem separation (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Y : Type) (_ : DecidableEq Y) (_ : Fintype Y) (f : Fn Y),
    Optimal (2*k) f ∧ Switches k f ∧ cost f = k+1 ∧ TwoMessages f (Nat.clog 2 (k+1)) := by
  have build (n : ℕ) : ∃ (Y : Type) (_ : DecidableEq Y) (_ : Fintype Y) (f : Fn Y),
      Optimal (2*n) f ∧ Switches n f := by
    induction n with
    | zero => exact ⟨Empty,inferInstance,inferInstance,0,zero_opt,zero_switches⟩
    | succ n ih =>
      obtain ⟨Y,dy,fy,f,opt,s⟩ := ih
      rw [Nat.mul_succ]
      exact ⟨Next Y,inferInstance,inferInstance,step f,opt.next,s.next⟩
  obtain ⟨Y,dy,fy,f,opt,s⟩ := build k
  exact ⟨Y,dy,fy,f,opt,s,even_cost opt hk,two_messages s⟩

/-- In the restricted indexing task, Bob names a position, and Alice's
reply is just one bit. Even on these inputs a one-way message must carry
k bits. This is a different protocol from the one for arbitrary inputs. -/
theorem restricted_protocol {k : ℕ} {f : Fn X} (h : Switches k f) (hk : 1 ≤ k) :
    ∃ (A : Word k → Cube X) (B : Fin k → Cube X)
      (ask : Fin k → Word (Nat.clog 2 k)) (reply : Word k → Word (Nat.clog 2 k) → Bool),
      (∀ w i, f (A w ∩ B i) = if w i then 1 else 0) ∧
      (∀ w i, reply w (ask i) = w i) ∧
      ∀ (n : ℕ) (send : Word k → Word n) (read : Word n → Fin k → ℝ),
        (∀ w i, read (send w) i = f (A w ∩ B i)) → k ≤ n := by
  obtain ⟨A,B,selectBit⟩ := indexing h
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (Word (Nat.clog 2 k)) by
      rw [Fintype.card_fin,word_card]
      exact Nat.le_pow_clog (by decide) _)
  refine ⟨A,B,enc,fun w m => w (Function.invFun enc m),selectBit,?_,?_⟩
  · intro w i
    simp [Function.leftInverse_invFun enc.injective i]
  · intro n send read ok
    have hi : Function.Injective send := by
      intro w v eq
      funext i
      have same := congrArg (fun m => read m i) eq
      rw [ok,ok,selectBit,selectBit] at same
      cases hw : w i <;> cases hv : v i <;> first | rfl | simp [hw,hv] at same
    have bound := Fintype.card_le_of_injective send hi
    rw [word_card,word_card] at bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end MobiusPaper
