import ExponentCompress
import CompressionWitness

namespace CompressionDelta
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Q19Second (org x z highZ target)
open Rest28Triple (Get)
open TerrasClock (orbit)
open RepairCore (Hi)
open CompressionEntry
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

-- Only arithmetic and a bounded physical comparison. The input d is the odd part.
def Case (t H : Nat) : Prop :=
  ∃ k l d n : Nat, k≠7 ∧ 99≤l ∧ l≤102 ∧ H=2*k+l ∧
    0<d ∧ d%2=1 ∧ 128*(2^H*d)=9*z.at t+7 ∧
    n≤785 ∧ orbit d n=orbit (3^(l+1)*d-1) n

def Guard (t : Nat) : Prop := ∃ H, Case t H

theorem all_heights (H : Nat) (hh : 99≤H) :
    ∃ n t₀ : Nat, 1≤n ∧ n≤785 ∧ ∀ v, Case (t₀+2^(7+H+n)*v) H := by
  obtain ⟨k,l,nk,hl,hu,eq⟩ := ExponentCompress.choose H hh
  obtain ⟨x,n,pos,odd,hn,le,ok⟩ := available l hl hu
  obtain ⟨t₀,F⟩ := crt H x n pos odd hn
  refine ⟨n,t₀,hn,le,fun v => ?_⟩
  obtain ⟨d,w,p,o,rfl,e⟩ := F v
  exact ⟨k,l,_,n,nk,hl,hu,eq,p,o,e,le,entry pos ok w⟩

private theorem to_seven {s e : Nat} (eq : 128*e=9*s+7) :
    ∃ j, s=113+128*j ∧ e=8+9*j := by
  have c : s=113+128*(s/128) := by omega
  exact ⟨s/128,c,by omega⟩

theorem outside_repair {t : Nat} (g : Guard t) : ¬RepairBoth.Guard1021 t := by
  obtain ⟨H,k,l,d,n,_,hl,_,hh,hd,_,eq,_⟩ := g
  obtain ⟨j,s,e⟩ := to_seven eq
  have dv : 65536 ∣ 2^H*d :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 16≤H by omega)) (Nat.dvd_mul_right _ _)
  have pd : 0<2^H*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  obtain ⟨v,hv⟩ := dv
  have w : RepairBoth.Landing 65536 16 (0+1) (z.at t) := by
    cases v with
    | zero =>
      rw [hv,Nat.mul_zero] at pd
      exact False.elim (Nat.lt_irrefl _ pd)
    | succ v =>
      have ve : 65536*(v+1)=8+9*j := hv.symm.trans e
      rw [Nat.mul_succ,Nat.add_comm] at ve
      refine ⟨v,?_⟩
      change Q19Decode.Walk (0+1) (z.at t) (65536+65536*v)
      rw [s,ve]
      exact Q19Decode.Walk.step j (Q19Decode.Walk.nil _)
  exact fun h => (RepairBoth.negative w).1 (RepairBoth.reentry h).2.1

theorem transfer (t : Nat) (g : Guard t) (get : Get (org t)) : Transfer (org t) := by
  obtain ⟨H,k,l,d,n,nk,hl,_,eqH,hd,_,eq,_,hit⟩ := g
  have mid : Converges d → Converges (3^(l+1)*d-1) := by
    intro start
    apply (converges_shift _ n).mp
    rw [← hit]
    exact (converges_shift _ n).mpr start
  have finish := ExponentCompress.conditional t H d k l hd nk hl eqH eq get mid
  obtain ⟨j,s,e⟩ := to_seven eq
  have low : orbit (z.at t) 7 = 2^H*d := by rw [s,e]; exact (RepairCore.seven j).1
  have high : orbit (highZ.at t) 7 = 27*(2^H*d)-1 := by
    rw [show highZ.at t=Hi (z.at t) by dsimp [highZ,Hi,z,Prog.at];omega,s,e]
    exact (RepairCore.seven j).2
  apply Q19Last.transfer_of_bridge t get
  have left := shift_meet x 2 z 0 (by decide +kernel) t
  have right := shift_meet highZ 0 target 2 (by decide +kernel) t
  intro start
  apply right
  apply (converges_shift _ 7).mp
  rw [high]
  apply finish
  rw [←low]
  exact (converges_shift _ 7).mpr (left start)

theorem each_height (H : Nat) (hh : 99≤H) :
    ∃ n t₀ : Nat, 1≤n ∧ n≤785 ∧ ∀ v,
      let t := t₀+2^(7+H+n)*v
      Case t H ∧ ¬RepairBoth.Guard1021 t ∧ (Get (org t) → Transfer (org t)) := by
  obtain ⟨n,t₀,lo,hi,F⟩ := all_heights H hh
  exact ⟨n,t₀,lo,hi,fun v => ⟨F v,outside_repair ⟨H,F v⟩,transfer _ ⟨H,F v⟩⟩⟩

def Added (i : Nat) := ∃ t, Guard t ∧ i=org t
def Updated (i : Nat) := RepairDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

theorem paid (i : Nat) (add : Added i) (get : Get i) : Transfer i := by
  obtain ⟨t,g,rfl⟩ := add
  exact transfer t g get

theorem inclusion (i : Nat) (add : Added i) : LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  obtain ⟨t,_,rfl⟩ := add
  exact ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u t))).1,
         (Rest28Mixed.fresh (Q19Mask.w (Q19Second.u t))).2⟩

theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 := by
  apply LastEvenDelta.restoreWith
    (fun i => ((LastEvenDelta.Added i ∨ NexoR7Delta.Added i) ∨ RepairDelta.Added i) ∨ Added i)
  · intro i h get
    rcases h with ((l|n)|r)|c
    · exact LastEvenDelta.paid i l get
    · exact NexoR7Delta.paid i n get
    · exact RepairDelta.paid i r get
    · exact paid i c get
  · intro i live out
    apply rem i live
    rintro ((((prev|last)|r7)|repair)|new)
    · exact out (.inl prev)
    · exact out (.inr (.inl (.inl (.inl last))))
    · exact out (.inr (.inl (.inl (.inr r7))))
    · exact out (.inr (.inl (.inr repair)))
    · exact out (.inr (.inr new))

theorem after_active : RepairDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => RepairDelta.after_active.mp
     (K16Rest28Q19LastThreeOneUnion.remaining_iff.mp (restore_local rem))⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  RepairDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬RepairDelta.Updated i ∧ Updated i) ↔ (Added i ∧ ¬RepairDelta.Updated i) := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(inclusion i added).1,out,.inr added⟩

theorem retain {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Updated i := by
  rintro (prev|⟨t,_,rfl⟩)
  · exact RepairDelta.retain old off167 off1021 prev
  · exact off1021 (by unfold org Q19Mask.org Rest28Shadow34.a Rest28Shadow34.ad;omega)

open CompressionWitness (T)
theorem height116 : Case T 116 := by
  obtain ⟨p,o,ok,e⟩ := CompressionWitness.point
  exact ⟨8,100,CompressionWitness.X+2^785*CompressionWitness.W,785,by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel,e,by decide,entry p ok CompressionWitness.W⟩

theorem net116 : LiveNow (org T) ∧ ¬RepairDelta.Updated (org T) ∧ Updated (org T) :=
  (exact_delta_after_active _).mpr ⟨⟨T,⟨116,height116⟩,rfl⟩, CompressionWitness.fresh.2⟩

end CompressionDelta
