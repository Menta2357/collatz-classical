import FrontierHalf
import FrontierOuterFull
namespace FrontierHalfFull
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open FrontierHalf (origin W)
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

theorem badClass (t : Nat) (ih : Below (origin (6+9*t))) : Transfer (origin (6+9*t)) := by
  have ha : origin (6+9*t) = 745814511361479763+986049380773527552*t := by unfold origin; omega
  have h := CentralBridge.below _ ih
  rw [ha] at h

  have pj := GapSkewFast103.paid 745814511361479763 986049380773527552 45986007681554431 60798594969501696 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pb := GapSkewFast103.paid 745814511361479763 986049380773527552 29497546591933525 38999023360671744 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pc := GapSkewFast103.paid 745814511361479763 986049380773527552 66369479831850429 87747802561511424 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pk := GapSkewFast103.paid 745814511361479763 986049380773527552 11496501920388607 15199648742375424 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have m0 := shift_meet (xp ⟨745814511361479763,986049380773527552⟩) 0 (xp ⟨45986007681554431,60798594969501696⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  change Converges (X (745814511361479763+986049380773527552*t)) → Converges (X (45986007681554431+60798594969501696*t)) at m0
  have m1 := shift_meet (yp ⟨45986007681554431,60798594969501696⟩) 29 (xp ⟨29497546591933525,38999023360671744⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  change Converges (Y (45986007681554431+60798594969501696*t)) → Converges (X (29497546591933525+38999023360671744*t)) at m1
  have m2 := shift_meet (yp ⟨29497546591933525,38999023360671744⟩) 22 (xp ⟨66369479831850429,87747802561511424⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  change Converges (Y (29497546591933525+38999023360671744*t)) → Converges (X (66369479831850429+87747802561511424*t)) at m2
  have m3 := shift_meet (yp ⟨66369479831850429,87747802561511424⟩) 22 ⟨106311073529485034,140555012843280384⟩ 10 (by decide +kernel) t
  rw [yp_at] at m3
  change Converges (Y (66369479831850429+87747802561511424*t)) → Converges (106311073529485034+140555012843280384*t) at m3
  have m4 := shift_meet ⟨1312482389252903,1735247072139264⟩ 0 (xp ⟨11496501920388607,15199648742375424⟩) 38 (by decide +kernel) t
  rw [xp_at] at m4
  change Converges (1312482389252903+1735247072139264*t) → Converges (X (11496501920388607+15199648742375424*t)) at m4
  have m5 := shift_meet (yp ⟨11496501920388607,15199648742375424⟩) 37 (xp ⟨6555010353763005,8666449635704832⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at m5
  change Converges (Y (11496501920388607+15199648742375424*t)) → Converges (X (6555010353763005+8666449635704832*t)) at m5
  have hW : W (6+9*t) = 1312482389252903+1735247072139264*t := by unfold W; omega
  have hL : 81*W (6+9*t)-109 = 106311073529485034+140555012843280384*t := by unfold W; omega
  rw [←hL] at m3
  rw [←hW] at m4
  let v : Nat := 14058471920+17414258688*(6+9*t)
  have hA : Salida545875.a v = origin (6+9*t) := by unfold Salida545875.a v origin; omega
  have hB : Salida545875.b v = 6555010353763005+8666449635704832*t := by unfold Salida545875.b v; omega
  have hv := CentralBridge.below _ ih
  rw [←hA] at hv ⊢
  apply Salida545875.viaExit v hv
  intro hx
  rw [hA,ha] at hx
  rw [hB]
  have pm := GapSkewFast103.paid 745814511361479763 986049380773527552 27999624304061907 37018604205637632 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pn := GapSkewFast103.paid 745814511361479763 986049380773527552 123045223992459 162679413013056 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have t0 := shift_meet ⟨106311073529485034,140555012843280384⟩ 11 (xp ⟨27999624304061907,37018604205637632⟩) 17 (by decide +kernel) t
  have t1 := shift_meet (yp ⟨27999624304061907,37018604205637632⟩) 15 (xp ⟨123045223992459,162679413013056⟩) 4 (by decide +kernel) t
  have t2 := shift_meet (yp ⟨123045223992459,162679413013056⟩) 0 ⟨1312482389252903,1735247072139264⟩ 5 (by decide +kernel) t
  rw [xp_at] at t0
  rw [yp_at,xp_at] at t1
  rw [yp_at] at t2
  change Converges (106311073529485034+140555012843280384*t) → Converges (X (27999624304061907+37018604205637632*t)) at t0
  rw [←hL] at t0
  have mid : Converges (81*W (6+9*t)-109) → Converges (W (6+9*t)) := by
    intro h0
    rw [hW]
    exact t2 (pn (t1 (pm (t0 h0))))
  exact m5 (pk (m4 (mid (m3 (pc (m2 (pb (m1 (pj (m0 hx))))))))))
#print axioms badClass

theorem all (u : Nat) (ih : Below (origin u)) : Transfer (origin u) := by
  by_cases z : u%9=6
  · have eq : u=6+9*(u/9) := by
      have h := Nat.mod_add_div u 9
      omega
    rw [eq] at ih ⊢
    exact badClass _ ih
  · exact FrontierHalf.transfer _ z ih

def Cut (i : Nat) : Prop := ∃ u, i=origin u

theorem remaining_iff : Remaining0 ↔ Rest Cut := by
  refine ⟨fun rem i hl _ => rem i hl.1 hl.2, ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    by_cases hit : Cut i
    · obtain ⟨u,rfl⟩ := hit
      apply all u
      intro j hj down
      have low : newRank j<n := by unfold NewDown at down; omega
      exact rec _ low j rfl hj
    · exact ext i live hit
  exact fun i hp hn => aux _ i rfl ⟨hp,hn⟩

theorem pending (u : Nat) : Salida545875.Pending (origin u) := by
  have eq : origin u = Salida545875.a (14058471920+17414258688*u) := by unfold origin Salida545875.a; omega
  rw [eq]
  exact Salida545875.activeA _
theorem strict_over_full : Cut (origin 1) ∧ LiveNow (origin 1) ∧ ¬FrontierOuterFull.Cut (origin 1) := by
  have h (v : Nat) : origin 1 ≠ NineCRT.origin v := by
    unfold origin NineCRT.origin NineCRT.idx
    omega
  refine ⟨⟨1,rfl⟩,⟨pending 1,?_⟩,?_⟩
  · rintro ⟨v,_,_,e⟩
    exact h v e
  · rintro ⟨v,e⟩
    exact h v e
#print axioms all
#print axioms remaining_iff
#print axioms strict_over_full
end FrontierHalfFull
