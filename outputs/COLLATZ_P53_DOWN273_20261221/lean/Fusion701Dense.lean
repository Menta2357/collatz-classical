import Dense
import Entrada701Densa
import Entrada545875WideCandidate
import Entrada545875Sibling

namespace Entrance1107
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit shortcut orbit_add)
open Salida545875 (a b Restricted Pending)
open P53Balance (newRank NewDown)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

theorem physical (n x : Nat) : run n x = orbit x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,Nat.add_comm n 1,orbit_add]
    have h : T x = shortcut x := by unfold T shortcut; split <;> split <;> omega
    rw [h]
    rfl

def Joined (t n : Nat) : Prop :=
  orbit (X (a t)) (21+n) = orbit (X (b t)) (11+n)

/-- The clock condition is finite for a given parameter. -/
def Short (t : Nat) : Prop := ∃ n : Nat, 2^n ≤ 2*(t+1) ∧ Joined t n

theorem entrance {t n : Nat} (h : Joined t n) :
    Converges (X (a t)) → Converges (X (b t)) := by
  intro hx
  have hc := (converges_shift (X (a t)) (21+n)).mpr hx
  unfold Joined at h
  rw [h] at hc
  exact (converges_shift (X (b t)) (11+n)).mp hc

/-- All the parameters belong to the requested progression. No input
    convergence or induction hypothesis is needed to produce the physical meet. -/
theorem everyProgression (r m : Nat) (hm : 0 < m) :
    ∃ i d n : Nat, 0 < d ∧ ∀ s : Nat,
      let t := r+m*(i+d*s)
      2^n ≤ 2*(t+1) ∧ Joined t n := by
  obtain ⟨i,d,n,hd,hs⟩ := suffix701 r m hm
  refine ⟨i+d*2^n,d,n,hd,fun s => ?_⟩
  let t := r+m*(i+d*2^n+d*s)
  have low : 2^n ≤ d*2^n := Nat.le_mul_of_pos_left _ hd
  have hi : i+d*2^n+d*s ≤ m*(i+d*2^n+d*s) := Nat.le_mul_of_pos_left _ hm
  refine ⟨by omega,?_⟩
  change Joined t n
  unfold Joined
  rw [orbit_add,orbit_add (X (b t)),(Entrada701Densa.leftPrefix t).1,
      (Entrada701Densa.rightPrefix t).1,←physical,←physical]
  have z := hs (2^n+s)
  rw [Nat.mul_add d,←Nat.add_assoc i] at z
  exact z

theorem paidEveryProgression (r m : Nat) (hm : 0 < m) :
    ∃ i d : Nat, 0 < d ∧ ∀ s : Nat,
      let t := r+m*(i+d*s)
      Pending (a t) ∧ Short t ∧ (Converges (X (a t)) → Converges (X (b t))) ∧
      (Restricted (a t) → Transfer (a t)) := by
  obtain ⟨i,d,n,hd,h⟩ := everyProgression r m hm
  refine ⟨i,d,hd,fun s => ?_⟩
  obtain ⟨hu,hj⟩ := h s
  exact ⟨Salida545875.activeA _,⟨n,hu,hj⟩,entrance hj,
         fun ih => Salida545875.viaExit _ ih (entrance hj)⟩

theorem concrete (s : Nat) : Short (Entrada701Densa.t s) := by
  refine ⟨23,by unfold Entrada701Densa.t; omega,?_⟩
  exact (Entrada701Densa.leftBook s).1.trans (Entrada701Densa.rightBook s).1.symm

/-- An independent exit for points that cannot meet at the chosen offset. -/
def Terminal (t : Nat) : Prop := ∃ n : Nat, n ≤ 109 ∧ orbit (X (b t)) n = 1
theorem terminalTwo : Terminal 2 := by
  refine ⟨109, Nat.le_refl _, ?_⟩
  unfold X b
  decide +kernel

/-- Local comparison only. The active definition is unchanged. -/
def Sibling (x : Nat) : Prop :=
  ∃ s : Nat, x=a (1975568+2834352*s) ∧ s%9≠1
def Added (x : Nat) : Prop := Entrada545875Wide.Extra x ∨ Sibling x ∨
    ∃ t, x=a t ∧ (Short t ∨ t=0 ∨ Terminal t)
def Rest : Prop := ∀ i, Pending i → ¬Added i → Transfer i

theorem real {x : Nat} (e : Added x) : Pending x := by
  rcases e with h|⟨s,rfl,_⟩|⟨t,rfl,_⟩
  · exact Entrada545875Wide.extra_pending h
  · exact Salida545875.activeA _
  · exact Salida545875.activeA t

theorem pay {x : Nat} (e : Added x) (ih : Restricted x) : Transfer x := by
  rcases e with ⟨s,rfl⟩|⟨s,rfl,hs⟩|⟨t,rfl,cond⟩
  · exact Entrada545875Wide.finishWide s ih
  · have eq : a (1975568+2834352*s) = 12429199692883+17832200896512*s := by
      unfold a
      omega
    rw [eq] at ih ⊢
    exact Entrada545875Sibling.finishSibling s hs ih
  rcases cond with ⟨n,_,h⟩|rfl|term
  · exact Salida545875.viaExit _ ih (entrance h)
  · exact Entrada701Densa.transferZero ih
  · obtain ⟨n,_,h⟩ := term
    exact Salida545875.viaExit _ ih (fun _ => ⟨n,h⟩)

theorem candidate_iff :
    CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Rest := by
  constructor
  · exact fun h i hp _ => Salida545875.scope.mp h i hp
  · intro ext
    apply Salida545875.scope.mpr
    have all : ∀ n : Nat, ∀ i : Nat, newRank i=n → Pending i → Transfer i := by
      intro n
      refine Nat.strongRecOn n ?_
      intro n ih i hR hp
      by_cases e : Added i
      · apply pay e
        intro j jp jd
        have low : newRank j<n := by unfold NewDown at jd; omega
        exact ih _ low _ rfl jp
      · exact ext i hp e
    exact fun i hp => all _ _ rfl hp

private theorem differentPhases (n : Nat) :
    (orbit 1 n=1 ∧ orbit 2 n=2) ∨ (orbit 1 n=2 ∧ orbit 2 n=1) := by
  induction n with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    rw [TerrasClock.orbit_succ,TerrasClock.orbit_succ]
    rcases ih with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> decide

theorem noJoinedTwo (n : Nat) : ¬Joined 2 n := by
  intro h
  unfold Joined at h
  have same := congrArg (fun z => orbit z 177) h
  change orbit (orbit _ _) 177 = orbit (orbit _ _) 177 at same
  rw [←orbit_add,←orbit_add,show 21+n+177=198+n by omega,
      show 11+n+177=188+n by omega,orbit_add,orbit_add (X (b 2))] at same
  have ha : orbit (X (a 2)) 198=1 := by unfold X a; decide +kernel
  have hb : orbit (X (b 2)) 188=2 := by unfold X b; decide +kernel
  rw [ha,hb] at same
  have h12 := differentPhases n
  omega

end Entrance1107
