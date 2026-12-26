import ShadowBurdaGenericFreshV2
namespace ShadowBurdaGenericCheck
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open GapSeven205Compose (masks)
open ShadowBurdaGenericGroup
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def modCheck (b : Nat) (p : Nat×Nat) : Bool :=
  decide (b%Nat.gcd 2048 p.1 ≠ p.2%Nat.gcd 2048 p.1)
def liveCheck (b : Nat) : Bool :=
  decide (b<2048) &&
    ShadowBurdaGenericLiveV3.mods.all (modCheck b) &&
    masks.all (modCheck b) &&
    decide (b%Nat.gcd 2048 R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd 2048 R107Adaptive.row.d)
def check (b : Nat) : Bool :=
  liveCheck b &&
    ShadowBurdaGenericFreshV2.excluded.all (fun r => decide (b≠r)) &&
    PortNightSeparation.oldRows.all (fun z => decide (b%Nat.gcd 2048 z.2 ≠ z.1%Nat.gcd 2048 z.2))

theorem liveSound (b : Nat) (h : liveCheck b=true) : ShadowBurdaGenericLiveV3.Guard b := by
  simp only [liveCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨lt,ma⟩,mb⟩,r⟩ := h
  refine ⟨of_decide_eq_true lt,?_,?_,of_decide_eq_true r⟩
  · intro m r mem
    exact of_decide_eq_true (List.all_eq_true.mp ma (m,r) mem)
  · intro m r mem
    exact of_decide_eq_true (List.all_eq_true.mp mb (m,r) mem)
theorem sound (b : Nat) (h : check b=true) : ShadowBurdaGenericFreshV2.Guard b := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨l,e⟩,o⟩ := h
  refine ⟨liveSound b l,?_,?_⟩
  · intro r mem
    exact of_decide_eq_true (List.all_eq_true.mp e r mem)
  · intro z mem
    exact of_decide_eq_true (List.all_eq_true.mp o z mem)

def phases := (List.range 2048).filter check
theorem phaseSound (b : Nat) (mem : b∈phases) : ShadowBurdaGenericFreshV2.Guard b :=
  sound b (List.mem_filter.mp mem).2

theorem affineOfMod (p : Prog) (n : Nat) (h : n%p.d=p.a) :
    n=p.at (n/p.d) := by
  unfold Prog.at
  rw [←h,Nat.mod_add_div]

theorem net (g : Shape) (e : Entry) (k : Nat)
    (ent : validEntry g e k=true) (de : e.root.d=2048)
    (safe : check e.root.a=true)
    (t : Nat) (h3 : e.root.at t%3≠2) (h54 : e.root.at t%54≠9)
    (r : PairRow) (pr : valid g r=true)
    (hm : e.base.at t%r.root.d=r.root.a) :
    LiveNow (e.root.at t) ∧ ¬CompressionDelta.Updated (e.root.at t) ∧
    (e.root.at t)%2048≠1037 ∧ (e.root.at t)%2048≠1663 ∧
    (e.root.at t)%2048≠471 ∧ (e.root.at t)%2048≠1175 ∧ Transfer (e.root.at t) := by
  have E := affineOfMod r.root (e.base.at t) hm
  have H := ShadowBurdaGenericGroup.transfer g e k ent t r pr _ E
  have eq : e.root.at t=ShadowBurdaGenericFreshV2.a e.root.a t := by simp [Prog.at,de,ShadowBurdaGenericFreshV2.a]
  rw [eq] at h3 h54 H ⊢
  obtain ⟨l,c,x,y,z,w⟩ := ShadowBurdaGenericFreshV2.net e.root.a t (sound _ safe) h3 h54
  exact ⟨l,c,x,y,z,w,H⟩

def inv : Nat → Nat
  | 1 => 1
  | 3 => 2731
  | 9 => 3641
  | 27 => 6675
  | 81 => 2225
  | 243 => 6203
  | 729 => 7529
  | 2187 => 7971
  | 6561 => 2657
  | 19683 => 6347
  | 59049 => 7577
  | 177147 => 7987
  | _ => 0
def start (e : Entry) (r : PairRow) : Nat :=
  ((r.root.a+r.root.d-e.base.a%r.root.d)*inv e.base.d)%r.root.d
def validCRT (e : Entry) (r : PairRow) : Bool :=
  decide ((e.base.at (start e r))%r.root.d=r.root.a ∧ start e r<r.root.d)
theorem crt (e : Entry) (r : PairRow) (ok : validCRT e r=true) (w : Nat) :
    (e.base.at (start e r+r.root.d*w))%r.root.d=r.root.a := by
  have H := of_decide_eq_true ok
  have ex : e.base.at (start e r+r.root.d*w) =
      e.base.at (start e r)+r.root.d*(e.base.d*w) := by
    simp only [Prog.at,Nat.mul_add,Nat.add_assoc]
    ac_rfl
  rw [ex,Nat.add_mul_mod_self_left,H.1]

def cylinder (e : Entry) (r : PairRow) (w : Nat) := e.root.at (start e r+r.root.d*w)

theorem cylinderNet (g : Shape) (e : Entry) (k : Nat)
    (ent : validEntry g e k=true) (de : e.root.d=2048)
    (safe : check e.root.a=true)
    (r : PairRow) (pr : valid g r=true) (ok : validCRT e r=true) (w : Nat)
    (h3 : cylinder e r w%3≠2) (h54 : cylinder e r w%54≠9) :
    LiveNow (cylinder e r w) ∧ ¬CompressionDelta.Updated (cylinder e r w) ∧
    (cylinder e r w)%2048≠1037 ∧ (cylinder e r w)%2048≠1663 ∧
    (cylinder e r w)%2048≠471 ∧ (cylinder e r w)%2048≠1175 ∧ Transfer (cylinder e r w) :=
  net g e k ent de safe _ h3 h54 r pr (crt e r ok w)

theorem witness : check 59=true := by decide +kernel
#eval phases.length
end ShadowBurdaGenericCheck
