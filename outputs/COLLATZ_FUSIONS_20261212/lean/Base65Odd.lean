import TernaryReduction

namespace Base65Odd
open TernaryBridge TernaryFamilies Nexo701

def seed (t : Nat) : Nat := 546815+663552*t
def shifted (u : Nat) : Nat := 768*(u+1)-118

private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (stable _)

private theorem anchorX (t : Nat) : run 2 (X (50570+62208*t)) = 37928+46656*t := by
  have h0 : run 0 (X (50570+62208*t)) = 151712+186624*t := by unfold run X; omega
  have h1 : run 1 (X (50570+62208*t)) = 75856+93312*t := by
    change F (run 0 (X (50570+62208*t))) = _
    rw [h0]
    unfold F
    split <;> omega
  change F (run 1 (X (50570+62208*t))) = _
  rw [h1]
  unfold F
  split <;> omega

private theorem anchorCut (t : Nat) : run 2 (9*(50570+62208*t)+8) = 341354+419904*t := by
  have h0 : run 0 (9*(50570+62208*t)+8) = 455138+559872*t := by unfold run ; omega
  have h1 : run 1 (9*(50570+62208*t)+8) = 227569+279936*t := by
    change F (run 0 (9*(50570+62208*t)+8)) = _
    rw [h0]
    unfold F
    split <;> omega
  change F (run 1 (9*(50570+62208*t)+8)) = _
  rw [h1]
  unfold F
  split <;> omega

private theorem middleX (t : Nat) : run 5 (X (44951+55296*t)) = 341354+419904*t := by
  have h0 : run 0 (X (44951+55296*t)) = 134855+165888*t := by unfold run X; omega
  have h1 : run 1 (X (44951+55296*t)) = 202283+248832*t := by
    change F (run 0 (X (44951+55296*t))) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (X (44951+55296*t)) = 303425+373248*t := by
    change F (run 1 (X (44951+55296*t))) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (X (44951+55296*t)) = 455138+559872*t := by
    change F (run 2 (X (44951+55296*t))) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (X (44951+55296*t)) = 227569+279936*t := by
    change F (run 3 (X (44951+55296*t))) = _
    rw [h3]
    unfold F
    split <;> omega
  change F (run 4 (X (44951+55296*t))) = _
  rw [h4]
  unfold F
  split <;> omega

private theorem middleCut (t : Nat) : run 5 (9*(44951+55296*t)+8) = 341354+419904*t := by
  have h0 : run 0 (9*(44951+55296*t)+8) = 404567+497664*t := by unfold run ; omega
  have h1 : run 1 (9*(44951+55296*t)+8) = 606851+746496*t := by
    change F (run 0 (9*(44951+55296*t)+8)) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (9*(44951+55296*t)+8) = 910277+1119744*t := by
    change F (run 1 (9*(44951+55296*t)+8)) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (9*(44951+55296*t)+8) = 1365416+1679616*t := by
    change F (run 2 (9*(44951+55296*t)+8)) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (9*(44951+55296*t)+8) = 682708+839808*t := by
    change F (run 3 (9*(44951+55296*t)+8)) = _
    rw [h3]
    unfold F
    split <;> omega
  change F (run 4 (9*(44951+55296*t)+8)) = _
  rw [h4]
  unfold F
  split <;> omega

private theorem seedX (t : Nat) : run 2 (X (seed t)) = 3691007+4478976*t := by
  have h0 : run 0 (X (seed t)) = 1640447+1990656*t := by unfold run X seed; omega
  have h1 : run 1 (X (seed t)) = 2460671+2985984*t := by
    change F (run 0 (X (seed t))) = _
    rw [h0]
    unfold F
    split <;> omega
  change F (run 1 (X (seed t))) = _
  rw [h1]
  unfold F
  split <;> omega

private theorem shiftX (t : Nat) : run 10 (X (shifted (seed t))) = 3691007+4478976*t := by
  have h0 : run 0 (X (shifted (seed t))) = 1259863712+1528823808*t := by unfold run X shifted seed; omega
  have h1 : run 1 (X (shifted (seed t))) = 629931856+764411904*t := by
    change F (run 0 (X (shifted (seed t)))) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (X (shifted (seed t))) = 314965928+382205952*t := by
    change F (run 1 (X (shifted (seed t)))) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (X (shifted (seed t))) = 157482964+191102976*t := by
    change F (run 2 (X (shifted (seed t)))) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (X (shifted (seed t))) = 78741482+95551488*t := by
    change F (run 3 (X (shifted (seed t)))) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (X (shifted (seed t))) = 39370741+47775744*t := by
    change F (run 4 (X (shifted (seed t)))) = _
    rw [h4]
    unfold F
    split <;> omega
  have h6 : run 6 (X (shifted (seed t))) = 59056112+71663616*t := by
    change F (run 5 (X (shifted (seed t)))) = _
    rw [h5]
    unfold F
    split <;> omega
  have h7 : run 7 (X (shifted (seed t))) = 29528056+35831808*t := by
    change F (run 6 (X (shifted (seed t)))) = _
    rw [h6]
    unfold F
    split <;> omega
  have h8 : run 8 (X (shifted (seed t))) = 14764028+17915904*t := by
    change F (run 7 (X (shifted (seed t)))) = _
    rw [h7]
    unfold F
    split <;> omega
  have h9 : run 9 (X (shifted (seed t))) = 7382014+8957952*t := by
    change F (run 8 (X (shifted (seed t)))) = _
    rw [h8]
    unfold F
    split <;> omega
  change F (run 9 (X (shifted (seed t)))) = _
  rw [h9]
  unfold F
  split <;> omega

private theorem seedY (t : Nat) : run 13 (Y (seed t)) = 11824559+14348907*t := by
  have h0 : run 0 (Y (seed t)) = 14764025+17915904*t := by unfold run Y seed; omega
  have h1 : run 1 (Y (seed t)) = 22146038+26873856*t := by
    change F (run 0 (Y (seed t))) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (Y (seed t)) = 11073019+13436928*t := by
    change F (run 1 (Y (seed t))) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (Y (seed t)) = 16609529+20155392*t := by
    change F (run 2 (Y (seed t))) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (Y (seed t)) = 24914294+30233088*t := by
    change F (run 3 (Y (seed t))) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (Y (seed t)) = 12457147+15116544*t := by
    change F (run 4 (Y (seed t))) = _
    rw [h4]
    unfold F
    split <;> omega
  have h6 : run 6 (Y (seed t)) = 18685721+22674816*t := by
    change F (run 5 (Y (seed t))) = _
    rw [h5]
    unfold F
    split <;> omega
  have h7 : run 7 (Y (seed t)) = 28028582+34012224*t := by
    change F (run 6 (Y (seed t))) = _
    rw [h6]
    unfold F
    split <;> omega
  have h8 : run 8 (Y (seed t)) = 14014291+17006112*t := by
    change F (run 7 (Y (seed t))) = _
    rw [h7]
    unfold F
    split <;> omega
  have h9 : run 9 (Y (seed t)) = 21021437+25509168*t := by
    change F (run 8 (Y (seed t))) = _
    rw [h8]
    unfold F
    split <;> omega
  have h10 : run 10 (Y (seed t)) = 31532156+38263752*t := by
    change F (run 9 (Y (seed t))) = _
    rw [h9]
    unfold F
    split <;> omega
  have h11 : run 11 (Y (seed t)) = 15766078+19131876*t := by
    change F (run 10 (Y (seed t))) = _
    rw [h10]
    unfold F
    split <;> omega
  have h12 : run 12 (Y (seed t)) = 7883039+9565938*t := by
    change F (run 11 (Y (seed t))) = _
    rw [h11]
    unfold F
    split <;> omega
  change F (run 12 (Y (seed t))) = _
  rw [h12]
  unfold F
  split <;> omega

private theorem shiftY (t : Nat) : run 21 (Y (shifted (seed t))) = 11824559+14348907*t := by
  have h0 : run 0 (Y (shifted (seed t))) = 11338773410+13759414272*t := by unfold run Y shifted seed; omega
  have h1 : run 1 (Y (shifted (seed t))) = 5669386705+6879707136*t := by
    change F (run 0 (Y (shifted (seed t)))) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (Y (shifted (seed t))) = 8504080058+10319560704*t := by
    change F (run 1 (Y (shifted (seed t)))) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (Y (shifted (seed t))) = 4252040029+5159780352*t := by
    change F (run 2 (Y (shifted (seed t)))) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (Y (shifted (seed t))) = 6378060044+7739670528*t := by
    change F (run 3 (Y (shifted (seed t)))) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (Y (shifted (seed t))) = 3189030022+3869835264*t := by
    change F (run 4 (Y (shifted (seed t)))) = _
    rw [h4]
    unfold F
    split <;> omega
  have h6 : run 6 (Y (shifted (seed t))) = 1594515011+1934917632*t := by
    change F (run 5 (Y (shifted (seed t)))) = _
    rw [h5]
    unfold F
    split <;> omega
  have h7 : run 7 (Y (shifted (seed t))) = 2391772517+2902376448*t := by
    change F (run 6 (Y (shifted (seed t)))) = _
    rw [h6]
    unfold F
    split <;> omega
  have h8 : run 8 (Y (shifted (seed t))) = 3587658776+4353564672*t := by
    change F (run 7 (Y (shifted (seed t)))) = _
    rw [h7]
    unfold F
    split <;> omega
  have h9 : run 9 (Y (shifted (seed t))) = 1793829388+2176782336*t := by
    change F (run 8 (Y (shifted (seed t)))) = _
    rw [h8]
    unfold F
    split <;> omega
  have h10 : run 10 (Y (shifted (seed t))) = 896914694+1088391168*t := by
    change F (run 9 (Y (shifted (seed t)))) = _
    rw [h9]
    unfold F
    split <;> omega
  have h11 : run 11 (Y (shifted (seed t))) = 448457347+544195584*t := by
    change F (run 10 (Y (shifted (seed t)))) = _
    rw [h10]
    unfold F
    split <;> omega
  have h12 : run 12 (Y (shifted (seed t))) = 672686021+816293376*t := by
    change F (run 11 (Y (shifted (seed t)))) = _
    rw [h11]
    unfold F
    split <;> omega
  have h13 : run 13 (Y (shifted (seed t))) = 1009029032+1224440064*t := by
    change F (run 12 (Y (shifted (seed t)))) = _
    rw [h12]
    unfold F
    split <;> omega
  have h14 : run 14 (Y (shifted (seed t))) = 504514516+612220032*t := by
    change F (run 13 (Y (shifted (seed t)))) = _
    rw [h13]
    unfold F
    split <;> omega
  have h15 : run 15 (Y (shifted (seed t))) = 252257258+306110016*t := by
    change F (run 14 (Y (shifted (seed t)))) = _
    rw [h14]
    unfold F
    split <;> omega
  have h16 : run 16 (Y (shifted (seed t))) = 126128629+153055008*t := by
    change F (run 15 (Y (shifted (seed t)))) = _
    rw [h15]
    unfold F
    split <;> omega
  have h17 : run 17 (Y (shifted (seed t))) = 189192944+229582512*t := by
    change F (run 16 (Y (shifted (seed t)))) = _
    rw [h16]
    unfold F
    split <;> omega
  have h18 : run 18 (Y (shifted (seed t))) = 94596472+114791256*t := by
    change F (run 17 (Y (shifted (seed t)))) = _
    rw [h17]
    unfold F
    split <;> omega
  have h19 : run 19 (Y (shifted (seed t))) = 47298236+57395628*t := by
    change F (run 18 (Y (shifted (seed t)))) = _
    rw [h18]
    unfold F
    split <;> omega
  have h20 : run 20 (Y (shifted (seed t))) = 23649118+28697814*t := by
    change F (run 19 (Y (shifted (seed t)))) = _
    rw [h19]
    unfold F
    split <;> omega
  change F (run 20 (Y (shifted (seed t)))) = _
  rw [h20]
  unfold F
  split <;> omega

-- Both the anchor and the intermediate cut are discharged with Base0 alone.
theorem anchor {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (base : ∀ w, ¬3 ∣ (w+1) → ¬8192 ∣ (w+1) → P C w) (t : Nat) :
    P C (50570+62208*t) := by
  have middle : P C (44951+55296*t) := by
    obtain ⟨hx,hy,_,_⟩ := TernaryReduction.row9_8 (1664+2048*t)
    have hv : 23+27*(1664+2048*t)=44951+55296*t := by omega
    rw [hv] at hx hy
    apply TernaryFamilies.transfer stable hx hy (base _ (by omega) (by omega))
    intro cx
    have hh := (along stable 5 _).mp cx
    rw [middleX] at hh
    apply (along stable 5 _).mpr
    rw [middleCut]
    exact hh
  obtain ⟨hx,hy,_,_⟩ := TernaryReduction.row3_3 (5618+6912*t)
  have hu : 8+9*(5618+6912*t)=50570+62208*t := by omega
  have hv : 7+8*(5618+6912*t)=44951+55296*t := by omega
  rw [hu,hv] at hx hy
  apply TernaryFamilies.transfer stable hx hy middle
  intro cx
  have hh := (along stable 2 _).mp cx
  rw [anchorX] at hh
  have xEq : X (12642+15552*t)=37928+46656*t := by unfold X; omega
  have yEq : Y (12642+15552*t)=341354+419904*t := by unfold Y; omega
  rw [← xEq] at hh
  have cy := base (12642+15552*t) (by omega) (by omega) hh
  apply (along stable 2 _).mpr
  rw [anchorCut, ← yEq]
  exact cy

theorem odd_arm_meets (t : Nat) :
    run 2 (X (seed t)) = run 10 (X (shifted (seed t))) ∧
    run 13 (Y (seed t)) = run 21 (Y (shifted (seed t))) := by
  rw [seedX, shiftX, seedY, shiftY]
  exact ⟨rfl,rfl⟩

theorem base65_odd {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (base : ∀ w, ¬3 ∣ (w+1) → ¬8192 ∣ (w+1) → P C w) (t : Nat) :
    P C (seed t) := by
  have us : shifted (seed t)=50570+62208*(seed t/81) := by unfold shifted seed; omega
  have ps : P C (shifted (seed t)) := by rw [us]; exact anchor stable base _
  obtain ⟨hx,hy⟩ := odd_arm_meets t
  intro cx
  have cs := (along stable 2 _).mp cx
  rw [hx] at cs
  have cy := ps ((along stable 10 _).mpr cs)
  have ch := (along stable 21 _).mp cy
  rw [← hy] at ch
  exact (along stable 13 _).mpr ch

end Base65Odd
