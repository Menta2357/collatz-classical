import Job51EdgeSpecialGet167
namespace EdgeAllowedGet167
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (edge22 guard22 p22 b22 allowed22)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def B (r : Nat) : Prog := ⟨b22 r,488038239039168*32⟩
def Good (r : Nat) : Prop :=
  Var167.checkLeaf (1000000000000000000000000000000,1000000000000000000000000000000) (B r) ∧
  AutoRank.check weights522 ⟨edge22 r,182395784908505088*32,(B r).a,(B r).d⟩=true ∧
  (B r).a%2048≠167 ∧ (B r).a%2048≠1021 ∧
  JointGate92V7Last22Guard.AvoidGate (B r).a (B r).d
instance (r : Nat) : Decidable (Good r) := by unfold Good; infer_instance
theorem checked : allowed22.all (fun r => decide (Good r))=true := by decide +kernel
theorem uniform (t : Nat) (guard : guard22 t) (get : Rest28Triple.Get (edge22 t)) : Transfer (edge22 t) := by
  let r := t%32
  let u := t/32
  have er : t=r+32*u := by dsimp [r,u]; omega
  have hr : r∈allowed22 := by
    unfold allowed22
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by dsimp [r]; omega),?_⟩
    have H : r≠20 ∧ r≠28 := guard
    simp [H.1,H.2]
  obtain ⟨ck,rank,h167,h1021,gate⟩:=of_decide_eq_true (List.all_eq_true.mp checked _ hr)
  have he : edge22 t=edge22 r+(182395784908505088*32)*u := by rw [er]; unfold edge22;omega
  have gt := he ▸ get
  have hd : (B r).d%2048=0 := by change (488038239039168*32)%2048=0; decide +kernel
  have H : (B r).at u%2048=(B r).a%2048 := by
    change ((B r).a+(B r).d*u)%2048=_
    rw [Nat.add_mod,Nat.mul_mod,hd]
    simp
  have ep : Transfer ((⟨275662653598483,1542441841901568⟩ : Prog).at t) :=
    Rest28Triple.pay (a:=32597472855813117) (d:=182395784908505088) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have eb : Transfer ((B r).at u) :=
    Rest28Triple.pay (a:=edge22 r) (d:=182395784908505088*32) ck rank (by rw [H]; exact ⟨h167,h1021⟩) gate gt
  have eB : b22 t=(B r).at u := by
    change b22 t=b22 r+(488038239039168*32)*u
    unfold b22
    omega
  rw [←eB] at eb
  have e0 := shift_meet (xp ⟨32597472855813117,182395784908505088⟩) 41 (xp ⟨275662653598483,1542441841901568⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨275662653598483,1542441841901568⟩) 11 (xp ⟨87221386490145,488038239039168⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨87221386490145,488038239039168⟩) 0 (yp ⟨32597472855813117,182395784908505088⟩) 45 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (eb (e1 (ep (e0 hx))))
#print axioms checked
#print axioms uniform
end EdgeAllowedGet167
