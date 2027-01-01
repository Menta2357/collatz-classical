import FrontierOuterCut
namespace FrontierOuterFull
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open NineCRT (origin)
open CentralBridge (Below W LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

theorem badClass (t : Nat) (ih : Below (origin (3+9*t))) : Transfer (origin (3+9*t)) := by
  have ha : origin (3+9*t) = 745814511361479763+1972098761547055104*t := by unfold origin NineCRT.idx; omega
  have h := CentralBridge.below _ ih
  rw [ha] at h

  have pj := GapSkewFast103.paid 745814511361479763 1972098761547055104 45986007681554431 121597189939003392 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pb := GapSkewFast103.paid 745814511361479763 1972098761547055104 29497546591933525 77998046721343488 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pc := GapSkewFast103.paid 745814511361479763 1972098761547055104 66369479831850429 175495605123022848 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pk := GapSkewFast103.paid 745814511361479763 1972098761547055104 11496501920388607 30399297484750848 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have m0 := shift_meet (xp ⟨745814511361479763,1972098761547055104⟩) 0 (xp ⟨45986007681554431,121597189939003392⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  change Converges (X (745814511361479763+1972098761547055104*t)) → Converges (X (45986007681554431+121597189939003392*t)) at m0
  have m1 := shift_meet (yp ⟨45986007681554431,121597189939003392⟩) 29 (xp ⟨29497546591933525,77998046721343488⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  change Converges (Y (45986007681554431+121597189939003392*t)) → Converges (X (29497546591933525+77998046721343488*t)) at m1
  have m2 := shift_meet (yp ⟨29497546591933525,77998046721343488⟩) 22 (xp ⟨66369479831850429,175495605123022848⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  change Converges (Y (29497546591933525+77998046721343488*t)) → Converges (X (66369479831850429+175495605123022848*t)) at m2
  have m3 := shift_meet (yp ⟨66369479831850429,175495605123022848⟩) 22 ⟨106311073529485034,281110025686560768⟩ 10 (by decide +kernel) t
  rw [yp_at] at m3
  change Converges (Y (66369479831850429+175495605123022848*t)) → Converges (106311073529485034+281110025686560768*t) at m3
  have m4 := shift_meet ⟨1312482389252903,3470494144278528⟩ 0 (xp ⟨11496501920388607,30399297484750848⟩) 38 (by decide +kernel) t
  rw [xp_at] at m4
  change Converges (1312482389252903+3470494144278528*t) → Converges (X (11496501920388607+30399297484750848*t)) at m4
  have m5 := shift_meet (yp ⟨11496501920388607,30399297484750848⟩) 37 (xp ⟨6555010353763005,17332899271409664⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at m5
  change Converges (Y (11496501920388607+30399297484750848*t)) → Converges (X (6555010353763005+17332899271409664*t)) at m5
  have hW : W (3+9*t) = 1312482389252903+3470494144278528*t := by unfold W; omega
  have hL : 81*W (3+9*t)-109 = 106311073529485034+281110025686560768*t := by unfold W; omega
  rw [←hL] at m3
  rw [←hW] at m4
  let v : Nat := 14058471920+34828517376*(3+9*t)
  have hA : Salida545875.a v = origin (3+9*t) := by unfold Salida545875.a v origin NineCRT.idx; omega
  have hB : Salida545875.b v = 6555010353763005+17332899271409664*t := by unfold Salida545875.b v; omega
  have hv := CentralBridge.below _ ih
  rw [←hA] at hv ⊢
  apply Salida545875.viaExit v hv
  intro hx
  rw [hA,ha] at hx
  rw [hB]
  exact m5 (pk (m4 (CentralBridge.middle _ ih (m3 (pc (m2 (pb (m1 (pj (m0 hx))))))))))
#print axioms badClass

theorem all (u : Nat) (ih : Below (origin u)) : Transfer (origin u) := by
  by_cases z : u%9=3
  · have eq : u=3+9*(u/9) := by
      have h := Nat.mod_add_div u 9
      omega
    rw [eq] at ih ⊢
    exact badClass _ ih
  · exact FrontierOuter.transfer _ z ih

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

theorem strict_over_outer : Cut (origin 3) ∧ LiveNow (origin 3) ∧ ¬FrontierOuterCut.Cut (origin 3) := by
  have inj (v : Nat) (h : origin 3=origin v) : v=3 := by unfold origin NineCRT.idx at h; omega
  refine ⟨⟨3,rfl⟩,⟨Nine1107Complete.pending 3,?_⟩,?_⟩
  · rintro ⟨v,_,ht,h⟩
    obtain rfl := inj v h
    exact (by unfold NineCRT.Tri NineCRT.idx; decide +kernel : ¬NineCRT.Tri 3) ht
  · rintro ⟨v,ht,h⟩
    obtain rfl := inj v h
    exact ht rfl
#print axioms all
#print axioms remaining_iff
#print axioms strict_over_outer
end FrontierOuterFull
