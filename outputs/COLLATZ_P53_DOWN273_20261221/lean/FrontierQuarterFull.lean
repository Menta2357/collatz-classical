import FrontierQuarterOdd
namespace FrontierQuarterFull
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open FrontierQuarterMiddle (origin W L)
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

theorem badClass (t : Nat) (ih : Below (origin (1+9*t))) : Transfer (origin (1+9*t)) := by
  have ha : origin (1+9*t) = 252789820974715987+986049380773527552*t := by unfold origin; omega
  have h := CentralBridge.below _ ih
  rw [ha] at h

  have pj := GapSkewFast103.paid 252789820974715987 986049380773527552 15586710196803583 60798594969501696 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pb := GapSkewFast103.paid 252789820974715987 986049380773527552 9998034911597653 38999023360671744 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pc := GapSkewFast103.paid 252789820974715987 986049380773527552 22495578551094717 87747802561511424 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pk := GapSkewFast103.paid 252789820974715987 986049380773527552 3896677549200895 15199648742375424 t h
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have m0 := shift_meet (xp ⟨252789820974715987,986049380773527552⟩) 0 (xp ⟨15586710196803583,60798594969501696⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  change Converges (X (252789820974715987+986049380773527552*t)) → Converges (X (15586710196803583+60798594969501696*t)) at m0
  have m1 := shift_meet (yp ⟨15586710196803583,60798594969501696⟩) 29 (xp ⟨9998034911597653,38999023360671744⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  change Converges (Y (15586710196803583+60798594969501696*t)) → Converges (X (9998034911597653+38999023360671744*t)) at m1
  have m2 := shift_meet (yp ⟨9998034911597653,38999023360671744⟩) 22 (xp ⟨22495578551094717,87747802561511424⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  change Converges (Y (9998034911597653+38999023360671744*t)) → Converges (X (22495578551094717+87747802561511424*t)) at m2
  have m3 := shift_meet (yp ⟨22495578551094717,87747802561511424⟩) 22 ⟨36033567107844842,140555012843280384⟩ 10 (by decide +kernel) t
  rw [yp_at] at m3
  change Converges (Y (22495578551094717+87747802561511424*t)) → Converges (36033567107844842+140555012843280384*t) at m3
  have m4 := shift_meet ⟨444858853183271,1735247072139264⟩ 0 (xp ⟨3896677549200895,15199648742375424⟩) 38 (by decide +kernel) t
  rw [xp_at] at m4
  change Converges (444858853183271+1735247072139264*t) → Converges (X (3896677549200895+15199648742375424*t)) at m4
  have m5 := shift_meet (yp ⟨3896677549200895,15199648742375424⟩) 37 (xp ⟨2221785535910589,8666449635704832⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at m5
  change Converges (Y (3896677549200895+15199648742375424*t)) → Converges (X (2221785535910589+8666449635704832*t)) at m5
  have hW : W (1+9*t) = 444858853183271+1735247072139264*t := by unfold W; omega
  have hL : 81*W (1+9*t)-109 = 36033567107844842+140555012843280384*t := by unfold W; omega
  rw [←hL] at m3
  rw [←hW] at m4
  let v : Nat := 14058471920+8707129344+17414258688*(1+9*t)
  have hA : Salida545875.a v = origin (1+9*t) := by unfold Salida545875.a v origin; omega
  have hB : Salida545875.b v = 2221785535910589+8666449635704832*t := by unfold Salida545875.b v; omega
  have hv := CentralBridge.below _ ih
  rw [←hA] at hv ⊢
  apply Salida545875.viaExit v hv
  intro hx
  rw [hA,ha] at hx
  rw [hB]
  have mid := FrontierQuarterMiddle.middle (1+9*t) ih
  have he : L (1+9*t) = 81*W (1+9*t)-109 := by unfold L W; omega
  rw [he] at mid
  exact m5 (pk (m4 (mid (m3 (pc (m2 (pb (m1 (pj (m0 hx))))))))))
#print axioms badClass


theorem oddAll (t : Nat) (ih : Below (origin t)) : Transfer (origin t) := by
  by_cases z : t%9=1
  · have eq : t=1+9*(t/9) := by have h := Nat.mod_add_div t 9; omega
    rw [eq] at ih ⊢
    exact badClass _ ih
  · exact FrontierQuarterOdd.transfer _ z ih

def whole (v : Nat) := 88448257512461395+54780521154084864*v
theorem all (v : Nat) (ih : Below (whole v)) : Transfer (whole v) := by
  let t := v/2
  have e : v%2+2*t=v := Nat.mod_add_div v 2
  by_cases z : v%2=0
  · have e' : whole v=FrontierHalf.origin t := by unfold whole FrontierHalf.origin; omega
    rw [e'] at ih ⊢
    exact FrontierHalfFull.all _ ih
  · have h : v%2=1 := by omega
    have e' : whole v=origin t := by unfold whole origin; omega
    rw [e'] at ih ⊢
    exact oddAll _ ih

def Cut (i : Nat) : Prop := ∃ v, i=whole v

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

theorem pending (v : Nat) : Salida545875.Pending (whole v) := by
  have eq : whole v = Salida545875.a (14058471920+8707129344*v) := by unfold whole Salida545875.a; omega
  rw [eq]
  exact Salida545875.activeA _
theorem strict_over_half : Cut (whole 1) ∧ LiveNow (whole 1) ∧ ¬FrontierHalfFull.Cut (whole 1) := by
  refine ⟨⟨1,rfl⟩,⟨pending 1,?_⟩,?_⟩
  · rintro ⟨v,_,_,e⟩
    unfold whole NineCRT.origin NineCRT.idx at e
    omega
  · rintro ⟨v,e⟩
    unfold whole FrontierHalf.origin at e
    omega
#print axioms all
#print axioms remaining_iff
#print axioms strict_over_half
end FrontierQuarterFull
