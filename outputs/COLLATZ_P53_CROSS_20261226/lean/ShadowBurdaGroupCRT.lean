import ShadowBurdaGroupSafeActiveV2
namespace ShadowBurdaGroupCRT
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted CentralBridge
open ShadowBurdaGroup1Minus1 (Entry PairRow entries pairs)
open ShadowBurdaGroupSafeLiveV2 (safePhases)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧
  ∃ e : Entry, e∈entries ∧ e.root.a∈safePhases ∧ i%2048=e.root.a ∧
    ∃ r : PairRow, r∈pairs ∧ (e.base.at (i/2048))%r.root.d=r.root.a

theorem affineOfMod (p : Prog) (n : Nat) (h : n%p.d=p.a) :
    n=p.at (n/p.d) := by
  unfold Prog.at
  rw [←h,Nat.mod_add_div]

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧ i%2048∈safePhases ∧
    (¬∃ v : Nat, i=15373+16384*v) ∧
    (¬∃ v : Nat, i=99967+262144*v) ∧
    (¬∃ v : Nat, i=188887+524288*v) ∧ i%2048≠1175 ∧ Transfer i := by
  obtain ⟨h3,h54,e,mem,safe,phase,r,pr,hm⟩ := g
  let t:=i/2048
  have C := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaGroupSafeActiveV2.entryPhase e mem)
  have I : i=e.root.at t := by
    unfold t Prog.at
    rw [C.2,←phase,Nat.mod_add_div]
  have E := affineOfMod r.root (e.base.at t) hm
  rw [I] at h3 h54 ⊢
  exact ShadowBurdaGroupSafeActiveV2.net e mem t safe h3 h54 r pr _ E
def safeEntries := entries.filter (fun e => decide (e.root.a∈safePhases))
def inv : Nat → Nat
  | 729 => 7529
  | 2187 => 7971
  | 6561 => 2657
  | _ => 0
def start (e : Entry) (r : PairRow) : Nat :=
  ((r.root.a+r.root.d-e.base.a%r.root.d)*inv e.base.d)%r.root.d
def valid (e : Entry) (r : PairRow) : Bool :=
  decide ((e.base.at (start e r))%r.root.d=r.root.a ∧ start e r<r.root.d)
theorem allCRT : safeEntries.all (fun e => pairs.all (valid e))=true := by
  decide +kernel

theorem crt (e : Entry) (em : e∈entries) (safe : e.root.a∈safePhases)
    (r : PairRow) (pr : r∈pairs) (w : Nat) :
    (e.base.at (start e r+r.root.d*w))%r.root.d=r.root.a := by
  have sm : e∈safeEntries := by simp [safeEntries,em,safe]
  have ok := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allCRT e sm) r pr)
  have ex : e.base.at (start e r+r.root.d*w) =
      e.base.at (start e r)+r.root.d*(e.base.d*w) := by
    simp only [Prog.at,Nat.mul_add,Nat.add_assoc]
    ac_rfl
  rw [ex,Nat.add_mul_mod_self_left,ok.1]

def cylinder (e : Entry) (r : PairRow) (w : Nat) := e.root.at (start e r+r.root.d*w)
theorem guardOfCylinder (e : Entry) (em : e∈entries) (safe : e.root.a∈safePhases)
    (r : PairRow) (pr : r∈pairs) (w : Nat)
    (h3 : cylinder e r w%3≠2) (h54 : cylinder e r w%54≠9) : Guard (cylinder e r w) := by
  have chk := of_decide_eq_true (List.all_eq_true.mp ShadowBurdaGroupSafeActiveV2.entryPhase e em)
  have I : cylinder e r w = e.root.a+2048*(start e r+r.root.d*w) := by
    unfold cylinder Prog.at
    rw [chk.2]
  have D : cylinder e r w/2048=start e r+r.root.d*w := by rw [I]; omega
  have M : cylinder e r w%2048=e.root.a := by rw [I]; omega
  refine ⟨h3,h54,e,em,safe,M,r,pr,?_⟩
  rw [D]
  exact crt e em safe r pr w

theorem witness : Guard 27031 := by
  let e : Entry := ⟨⟨407,2048⟩,⟨435,2187⟩,false⟩
  let r : PairRow := ⟨⟨2,16⟩,4,⟨2,9⟩⟩
  exact ⟨by decide,by decide,e,by decide +kernel,by decide +kernel,by decide +kernel,r,by decide +kernel,by decide +kernel⟩
end ShadowBurdaGroupCRT
