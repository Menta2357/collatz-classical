import J22Rest28Phase33Q167
namespace ReverseQ64
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def Terminal (d : Nat) : Prop :=
  d%64=2 ∨ d%64=14 ∨ d%64=18 ∨ d%64=22 ∨ d%64=34 ∨ d%64=50 ∨ d%64=54
theorem terminal (d : Nat) (ok : Terminal d) : Converges (2+3*d) → Converges (1+d) := by
  unfold Terminal at ok
  rcases ok with h|h|h|h|h|h|h
  · have z := shift_meet ⟨8,192⟩ 6 ⟨3,64⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 8+192*(d/64)=2+3*d by omega, show 3+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨44,192⟩ 6 ⟨15,64⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 44+192*(d/64)=2+3*d by omega, show 15+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨56,192⟩ 6 ⟨19,64⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 56+192*(d/64)=2+3*d by omega, show 19+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨68,192⟩ 6 ⟨23,64⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 68+192*(d/64)=2+3*d by omega, show 23+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨104,192⟩ 6 ⟨35,64⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 104+192*(d/64)=2+3*d by omega, show 35+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨152,192⟩ 6 ⟨51,64⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 152+192*(d/64)=2+3*d by omega, show 51+64*(d/64)=1+d by omega] at z
  · have z := shift_meet ⟨164,192⟩ 6 ⟨55,64⟩ 6 (by decide +kernel) (d/64)
    dsimp [Prog.at] at z
    rwa [show 164+192*(d/64)=2+3*d by omega, show 55+64*(d/64)=1+d by omega] at z
theorem descend (n d : Nat) (ok : Terminal (3^n*d)) :
    Converges (2+3*(4^n*d)) → Converges (1+4^n*d) := by
  induction n generalizing d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at ok ⊢
    exact terminal d ok
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at ok
    rw [Nat.pow_succ,Nat.mul_assoc,show 4^n*(4*d)=4*(4^n*d) by ac_rfl]
    have step := ih (3*d) ok
    rw [show 4^n*(3*d)=3*(4^n*d) by ac_rfl] at step
    have l := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) (4^n*d)
    have r := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^n*d)
    dsimp [Prog.at] at l r
    rw [show 3*(4*(4^n*d))=12*(4^n*d) by omega]
    rw [show 3*(3*(4^n*d))=9*(4^n*d) by omega] at step
    exact fun a => r (step (l a))

def GoodQ (q : Nat) := ∃ s n d : Nat, q=2+4*s ∧ 1+3*s=4^n*d ∧ Terminal (3^n*d)
theorem bridge (q : Nat) (hq : GoodQ q) : Converges (9*q+2) → Converges q := by
  obtain ⟨s,n,d,rfl,e,ok⟩ := hq
  have f := descend n d ok
  rw [← e] at f
  have l := shift_meet ⟨20,36⟩ 2 ⟨5,9⟩ 0 (by decide +kernel) s
  have r := shift_meet ⟨2,3⟩ 0 ⟨2,4⟩ 2 (by decide +kernel) s
  dsimp [Prog.at] at l r
  rw [show 2+3*(1+3*s)=5+9*s by omega,show 1+(1+3*s)=2+3*s by omega] at f
  rw [show 9*(2+4*s)+2=20+36*s by omega]
  exact fun a => r (f (l a))

theorem includes (q : Nat) (h : Q167.GoodQ q) : GoodQ q := by
  obtain ⟨s,n,d,e,f,g⟩ := h
  refine ⟨s,n,d,e,f,?_⟩
  unfold Terminal
  omega
end ReverseQ64

namespace J22Rest28Phase33Q64
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def a : Nat := 5139679450293955581
def ad : Nat := 11673330234144325632
def leaves : List Prog := [⟨137367811877427807,311992186885373952⟩,⟨139241957305816863,316248778897380864⟩,⟨742623772297689939,1686660154119364608⟩,⟨72358353581525755,164341563462254592⟩,⟨3622002852236865,8226356490141696⟩]
def checks (p : Prog) : Bool :=
  J22Rest28RankedCore.leafCore a ad p.a p.d &&
  @decide (PortV7ExteriorGuard.Avoids p.a p.d) (by unfold PortV7ExteriorGuard.Avoids; infer_instance) &&
  decide (JointGate92V7Last22Guard.Avoid42 p.a p.d) &&
  decide (J22Rest28RankedCore.LateOK p.a p.d)
theorem checked : leaves.all checks=true := J22Rest28Phase33Q167.checked
private theorem pay (w : Nat) (p : Prog) (mem : p∈leaves)
    (ih : RankedUnion.Lower Joint1001.Candidate (a+ad*w)) : Transfer (p.a+p.d*w) := by
  have hc : checks p=true := List.all_eq_true.mp checked _ mem
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,ho⟩,h42⟩,hlate⟩ := hc
  exact J22Rest28RankedCore.pay a ad p.a p.d w ih hl (PortV7ExteriorGuard.notRemoved _ _ _ ho) h42 hlate
def q (w : Nat) := 88114051107587234+200126180395998828*w
def Guard (w : Nat) := ReverseQ64.GoodQ (q w)
theorem route (w : Nat) (g : Guard w) (ih : RankedUnion.Lower Joint1001.Candidate (a+ad*w)) : Transfer (a+ad*w) := by
  have p0 := pay w ⟨137367811877427807,311992186885373952⟩ (by simp [leaves]) ih
  have p1 := pay w ⟨139241957305816863,316248778897380864⟩ (by simp [leaves]) ih
  have p2 := pay w ⟨742623772297689939,1686660154119364608⟩ (by simp [leaves]) ih
  have p3 := pay w ⟨72358353581525755,164341563462254592⟩ (by simp [leaves]) ih
  have p4 := pay w ⟨3622002852236865,8226356490141696⟩ (by simp [leaves]) ih
  have H0 := shift_meet (xp ⟨5139679450293955581,11673330234144325632⟩) 53 (xp ⟨137367811877427807,311992186885373952⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨137367811877427807,311992186885373952⟩) 19 (xp ⟨139241957305816863,316248778897380864⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨139241957305816863,316248778897380864⟩) 0 (xp ⟨742623772297689939,1686660154119364608⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at H2
  have HL := shift_meet (yp ⟨742623772297689939,1686660154119364608⟩) 11 ⟨793026459968285108,1801135623563989452⟩ 0 (by decide +kernel) w
  have HR := shift_meet ⟨88114051107587234,200126180395998828⟩ 0 (xp ⟨72358353581525755,164341563462254592⟩) 33 (by decide +kernel) w
  rw [yp_at] at HL
  rw [xp_at] at HR
  dsimp [Prog.at] at HL HR
  have ev : 793026459968285108+1801135623563989452*w=9*q w+2 := by unfold q; omega
  rw [ev] at HL
  have H3 := fun hx => HR (ReverseQ64.bridge (q w) g (HL hx))
  have H4 := shift_meet (yp ⟨72358353581525755,164341563462254592⟩) 26 (xp ⟨3622002852236865,8226356490141696⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨3622002852236865,8226356490141696⟩) 17 (yp ⟨5139679450293955581,11673330234144325632⟩) 56 (by decide +kernel) w
  rw [yp_at,yp_at] at H5
  exact fun hx => H5 (p4 (H4 (p3 (H3 (p2 (H2 (p1 (H1 (p0 (H0 (hx)))))))))))
def Proposed (i : Nat) : Prop := ∃ w, Guard w ∧ i=a+ad*w
def Cut (i : Nat) := J22Rest20Lag3K17Bridge.Cut i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨w,g,rfl⟩ _ _ ih
  exact route w g ih
theorem joint : RankedUnion.Solves Joint1001.Candidate
    (fun i => J22Rest20Lag3K17Bridge.Proposed i ∨ Proposed i) := by
  intro i h live out ih
  exact h.elim (fun h => J22Rest20Lag3K17Bridge.solves i h live out ih) (fun h => solves i h live out ih)
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := by
  have e : Cut = (fun i => Joint1001.Candidate i ∨ (J22Rest20Lag3K17Bridge.Proposed i ∨ Proposed i)) := by
    funext i
    apply propext
    unfold Cut J22Rest20Lag3K17Bridge.Cut
    exact or_assoc
  rw [e]
  exact RankedUnion.cut joint
theorem active_remaining_iff : Rest J22Rest20Lag3K17Bridge.Cut ↔ Rest Cut :=
  J22Rest20Lag3K17Bridge.remaining_iff.symm.trans remaining_iff
theorem disjoint (w : Nat) : ¬J22Rest20Lag3K17Bridge.Proposed (a+ad*w) := by
  intro h
  obtain ⟨v,e⟩ := J22Rest20Phase33FiveLeaf.bridge_subset _ h
  unfold a ad J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
  omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬J22Rest20Lag3K17Bridge.Cut i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,out,old|p⟩
    · exact (out old).elim
    · exact p
  rintro ⟨w,g,rfl⟩
  have e : JointGate92V7Last22Guard.edge22 (28+64*w) = a+ad*w := by
    unfold a ad JointGate92V7Last22Guard.edge22
    omega
  have live := J22HistoricalGuardExact.edge_alive_fresh (28+64*w)
  rw [e] at live
  exact ⟨live.1,fun h => h.elim live.2 (disjoint w),.inr ⟨w,g,rfl⟩⟩
theorem includes_previous (i : Nat) (h : J22Rest28Phase33Q167.Proposed i) : Proposed i := by
  obtain ⟨w,g,e⟩ := h
  exact ⟨w,ReverseQ64.includes _ g,e⟩
end J22Rest28Phase33Q64
