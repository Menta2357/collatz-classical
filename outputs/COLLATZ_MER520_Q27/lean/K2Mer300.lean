import Mer297Direct

namespace K2Mer300
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (Transfer Converges)
open Mer273 (I J high a)
open P53Balance (weights522 NewDown newRank)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

abbrev Prior := K2Mer291.Updated
def Added (x : Nat) : Prop :=
  ∃ t : Nat, t%2048=1494 ∧ ¬Mer272R.Domain t ∧ x = I (high t)
def Updated (x : Nat) : Prop := Prior x ∨ Added x
def Remaining : Prop := Rest Updated

theorem phase {x : Nat} (h : Added x) : x%81=15 := by
  obtain ⟨t,_,_,rfl⟩ := h
  exact (Power263.indexAP (high t)).1

theorem retained (k : Nat) : LiveNow (J k) ∧ ¬Updated (J k) := by
  refine ⟨(K2Mer291.retained k).1, ?_⟩
  rintro (p | ⟨t,_,_,e⟩)
  · exact (K2Mer291.retained k).2 p
  · exact Mer271.cross81 k (high t) e

theorem auxExcluded (s : Nat) : ¬Added (a s) := by
  rintro ⟨t,_,_,e⟩
  exact Mer272R.aCross s (high t) e

theorem auxRetained (s : Nat) :
    LiveNow (a (Mer272R.keep s)) ∧ ¬Updated (a (Mer272R.keep s)) := by
  have h := K2Mer291.auxRetained s
  exact ⟨h.1,fun u => u.elim h.2 (auxExcluded _)⟩

theorem auxAlternative (t : Nat) (ph : t%2048=1494) :
    LiveNow (a t) ∧ ((Mer297.Meet (a t) ∧ Transfer (a t)) ∨ ¬Updated (a t)) := by
  obtain ⟨l,h⟩ := Mer297.aux t ph
  exact ⟨l,h.elim Or.inl (fun off => Or.inr (fun u => u.elim off (auxExcluded t)))⟩

theorem smallAux (x y : Nat) (e : 9*x+7=2^399*(3*y+2)) :
    4096*(2*y+1)<729*(2*x+1) := by
  have m := Nat.mul_le_mul_right (3*y+2) (by decide : 64 ≤ (2:Nat)^399)
  rw [←e] at m
  clear e
  omega

theorem auxWeight (t : Nat) (ph : t%2048=1494) : AutoRank.wt weights522 (a t)=1 :=
  Mer265.weight1137 ((Mer273.aPhase t).2.mpr ph)

theorem auxPrice (t : Nat) (ph : t%2048=1494) : NewDown (I (high t)) (a t) := by
  unfold NewDown newRank AutoRank.rank
  rw [(K2Mer276.weights (high t)).1,auxWeight t ph,Nat.one_mul,Nat.one_mul]
  exact smallAux _ _ (Mer272R.value t)

theorem price (t : Nat) :
    NewDown (I (high t)) (J (high t)) ∧ AutoRank.wt weights522 (I (high t)) = 1 ∧
    AutoRank.wt weights522 (J (high t)) = 1 :=
  ⟨Mer265.down (Power263.ap (high t)),Mer265.weights (Power263.ap (high t))⟩

theorem preserve_all_cuts (x : Nat) : Prior x → Updated x := Or.inl
theorem fresh {x : Nat} (h : Added x) : LiveNow x ∧ ¬Prior x := by
  obtain ⟨t,ph,off,rfl⟩ := h
  exact Mer297.fresh t ph off

theorem exact_delta (x : Nat) :
    (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔
      ∃ t : Nat, t%2048=1494 ∧ ¬Mer272R.Domain t ∧ x = I (high t) := by
  constructor
  · exact fun ⟨_,off,u⟩ => Or.resolve_left u off
  · exact fun h => ⟨(fresh h).1,(fresh h).2,.inr h⟩

theorem offDomain (s : Nat) : ¬Mer272R.Domain (5590+8192*s) := by
  rintro (⟨u,e⟩ | ⟨u,e⟩)
  · have eq := congrArg (fun z : Nat => z%8192) e
    change (5590+8192*s)%8192=(Mer272R.base+2^180*u)%8192 at eq
    rw [show 2^180*u=8192*(2^167*u) by ring,
        Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at eq
    exact (by decide : 5590%8192 ≠ Mer272R.base%8192) eq
  · have eq := congrArg (fun z : Nat => z%8192) e
    change (5590+8192*s)%8192=(Mer273.witness+2^43*u)%8192 at eq
    rw [show 2^43*u=8192*(2^30*u) by ring,
        Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at eq
    exact (by decide : 5590%8192 ≠ Mer273.witness%8192) eq

theorem witness (s : Nat) : Added (I (high (5590+8192*s))) :=
  ⟨5590+8192*s,by omega,offDomain s,rfl⟩

theorem gain (s : Nat) :
    let x := I (high (5590+8192*s))
    LiveNow x ∧ ¬Prior x ∧ Updated x :=
  (exact_delta _).mpr (witness s)

theorem outside (rem : Remaining) (x : Nat) (l : LiveNow x) (off : ¬Prior x)
    (ne : x%81≠15) : Transfer x :=
  rem x l (fun u => u.elim off (fun h => ne (phase h)))

theorem pay (rem : Remaining) (t : Nat) (ph : t%2048=1494) : Transfer (I (high t)) :=
  Mer297.pay t ph (outside rem)

theorem restore (rem : Remaining) : K2Mer291.Remaining := by
  intro x live off
  by_cases cut : Added x
  · obtain ⟨t,h,_,rfl⟩ := cut
    exact pay rem t h
  · exact rem x live (fun e => e.elim off cut)

theorem remaining_iff : K2Mer291.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)), restore⟩
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Mer291.convergence_iff_remaining.trans remaining_iff
end K2Mer300
