import J22Rest28EvenSixteen
import InputK17
namespace J22Rest20Lag3K17Bridge
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def a (r : Nat) := JointGate92V7Last22Guard.edge22 r
def ad : Nat := 186773283746309210112
def b (r : Nat) := (205891132094649*r+36796522425524)/8
def p (r : Nat) := (2097152*b r+1525249)/19683
def pd : Nat := 2807929681968365568
def selected : List Nat := [276,756]
def checks (r : Nat) : Bool :=
  J22Rest28RankedCore.leafCore (a r) ad (p r) pd &&
  @decide (PortV7ExteriorGuard.Avoids (p r) pd) (by unfold PortV7ExteriorGuard.Avoids; infer_instance) &&
  decide (JointGate92V7Last22Guard.Avoid42 (p r) pd) &&
  decide (J22Rest28RankedCore.LateOK (p r) pd)
theorem checked : selected.all checks=true := by decide +kernel
def mid (r w : Nat) : Nat := if r=276 then 1092997547054823401+4052555153018976267*w else 997544258344156175+1350851717672992089*w
def Guard (r w : Nat) : Prop := ∃ h m : Nat, mid r w+1=2^h*m ∧ 3^h*m%4=3
private theorem route276 (w : Nat) (g : Guard 276 w) (hp : Transfer (757314864032766667+2807929681968365568*w)) : Transfer (50373834107603217405+186773283746309210112*w) := by
  obtain ⟨h,m,eq,ok⟩ := g
  simp [mid] at eq
  have H := shift_meet (xp ⟨50373834107603217405,186773283746309210112⟩) 57 (xp ⟨757314864032766667,2807929681968365568⟩) 24 (by decide +kernel) w
  have T := shift_meet (yp ⟨757314864032766667,2807929681968365568⟩) 28 ⟨1092997547054823401,4052555153018976267⟩ 0 (by decide +kernel) w
  have G := shift_meet ⟨3278992641164470205,12157665459056928801⟩ 0 (yp ⟨50373834107603217405,186773283746309210112⟩) 61 (by decide +kernel) w
  rw [xp_at,xp_at] at H
  rw [yp_at] at T G
  dsimp [Prog.at] at T G
  have K := InputK17.adaptive h (1092997547054823401+4052555153018976267*w) m eq ok
  have eg : 3278992641164470205+12157665459056928801*w=3*(1092997547054823401+4052555153018976267*w)+2 := by omega
  rw [eg] at G
  exact fun hx => G (K (T (hp (H hx))))
private theorem route756 (w : Nat) (g : Guard 756 w) (hp : Transfer (2073531902455438027+2807929681968365568*w)) : Transfer (137923810863685659645+186773283746309210112*w) := by
  obtain ⟨h,m,eq,ok⟩ := g
  simp [mid] at eq
  have H := shift_meet (xp ⟨137923810863685659645,186773283746309210112⟩) 57 (xp ⟨2073531902455438027,2807929681968365568⟩) 24 (by decide +kernel) w
  have T := shift_meet (yp ⟨2073531902455438027,2807929681968365568⟩) 28 ⟨997544258344156175,1350851717672992089⟩ 0 (by decide +kernel) w
  have G := shift_meet ⟨2992632775032468527,4052555153018976267⟩ 0 (yp ⟨137923810863685659645,186773283746309210112⟩) 61 (by decide +kernel) w
  rw [xp_at,xp_at] at H
  rw [yp_at] at T G
  dsimp [Prog.at] at T G
  have K := InputK17.adaptive h (997544258344156175+1350851717672992089*w) m eq ok
  have eg : 2992632775032468527+4052555153018976267*w=3*(997544258344156175+1350851717672992089*w)+2 := by omega
  rw [eg] at G
  exact fun hx => G (K (T (hp (H hx))))
theorem route (r w : Nat) (hr : r∈selected) (g : Guard r w) (hp : Transfer (p r+pd*w)) : Transfer (a r+ad*w) := by
  unfold selected at hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl
  · exact route276 w g hp
  · exact route756 w g hp
theorem solve (r w : Nat) (hr : r∈selected) (g : Guard r w)
    (ih : RankedUnion.Lower Joint1001.Candidate (a r+ad*w)) : Transfer (a r+ad*w) := by
  have hc : checks r=true := List.all_eq_true.mp checked _ hr
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,ho⟩,h42⟩,hlate⟩ := hc
  have P := J22Rest28RankedCore.pay (a r) ad (p r) pd w ih hl (PortV7ExteriorGuard.notRemoved _ _ _ ho) h42 hlate
  exact route r w hr g P
def Proposed (i : Nat) : Prop := ∃ r w, r∈selected ∧ Guard r w ∧ i=a r+ad*w
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨r,w,hr,g,rfl⟩ _ _ ih
  exact solve r w hr g ih
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  rintro ⟨r,w,hr,g,rfl⟩
  have e : JointGate92V7Last22Guard.edge22 (r+1024*w) = a r+ad*w := by unfold a ad JointGate92V7Last22Guard.edge22; omega
  have live := J22HistoricalGuardExact.edge_alive_fresh (r+1024*w)
  rw [e] at live
  exact ⟨live.1,live.2,.inr ⟨r,w,hr,g,rfl⟩⟩
end J22Rest20Lag3K17Bridge
