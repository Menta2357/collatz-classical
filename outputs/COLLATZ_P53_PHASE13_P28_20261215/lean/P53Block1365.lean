import CollatzResidualBase0Rank0A1563P28Q37

/-! Local conditional payment of the entire class 1365 mod 2^20.
No call to an old exterior. The only possible calls exclude the full
phases 1365, 683 and 1563 mod 2048 simultaneously. -/
namespace P53Block1365

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563Clock (Live First)
open A1563P28Chain112 (Clean eligible)
open A11OrderedRestoration (JointHit Pays)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A111431 (Outside)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Block (i : Nat) : Prop := i%1048576=1365
def Mask (i : Nat) : Prop := i%2048=683 ∨ i%2048=1365 ∨ i%2048=1563
def Exterior : Prop := Outside (fun i => (Old i ∨ Added i) ∨ Mask i)
def Safe (i : Nat) : Prop := Clean i ∧ ¬Mask i
def level (i : Nat) := if i%2048=1365 then (1:Nat) else 0

def base (k : Nat) := 1365+1048576*k
def c (t : Nat) := 1365+2097152*t
def x (t : Nat) := 2731+4194304*t
def d (t : Nat) := 771+1179648*t
def good (t : Nat) := 1049941+4194304*t
def sibling (t : Nat) := 3147093+4194304*t
def u (t : Nat) := 210043+279936*t
def v (t : Nat) := 3360697+4478976*t
def w (t : Nat) := 18882571+25165824*t

theorem support {i : Nat} (h : Block i) : i%2048=1365 := by
  unfold Block at h
  omega

theorem lower {i j : Nat} (h : Block i) (s : Safe j) : level j < level i := by
  have n : j%2048≠1365 := fun e => s.2 (.inr (.inl e))
  simp only [level, if_pos (support h), if_neg n]
  decide

theorem safe (t : Nat) : Safe (d t) ∧ Safe (u t) ∧ Safe (v t) ∧ Safe (w t) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [Safe, Clean, Mask, d, u, v, w]
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> omega

theorem price (t : Nat) : x t = 2*c t+1 ∧ 16*d t = 9*c t+51 ∧ d t < c t := by
  unfold x c d
  omega

private theorem admissible {i : Nat} (cl : Clean i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) :
    Live i ∧ ¬(Old i ∨ Added i) := by
  have el := eligible i cl
  rcases cl with ⟨odd,-,-,-,n15,n17,n45,n103,n54,n205,n343,n443,n797,n1387,n1431,n1563,n1917⟩
  have prior := A7971387.priorNo54 i odd el n15 nd (by omega) n103 n54
    (fun hit => n17 (Base0Corte58Q12.removed58Phase hit))
  have nj : ¬JointHit i := by
    rintro (h1431 | h1917 | h1387)
    · exact n1431 (CollatzResidualBase0Rank0A111431.support h1431)
    · exact n1917 h1917
    · exact n1387 h1387
  have no797 : ¬Phase797 i := fun e => n797 e
  have n38 : ¬A1563R38.Hit i := fun h => n1563 (A1563R38.support h)
  refine ⟨⟨⟨prior,nf,n443,n205,n343,n38⟩,nj,no797⟩,?_⟩
  rintro ((((core | (((hit | row) | h4) | h36)) | (p34 | j33)) | j49) | (p28 | q37))
  · exact core.elim nj no797
  · exact n1563 (A1563Clock.support hit)
  · exact n1563 (A1563Cut47.support row)
  · exact n1563 (A1563H4.support h4)
  · exact n1563 (A1563Cut36.support h36)
  · exact n1563 (A1563Cut34.support p34)
  · exact n1563 (A1563P53J33Adapter.support j33)
  · exact n1563 (A1563J49.support j49)
  · obtain ⟨t,h,d0,rfl,_,_,_⟩ := p28
    exact n1563 (A1563P28Chain119.support t)
  · exact n1563 (A1563Q37.support q37)

/-- One pointwise call, only after all parent exclusions and the wider mask. -/
theorem pointwise (E : Exterior) {i : Nat} (s : Safe i) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  obtain ⟨⟨⟨prior,nf,n443,n205,n343,n38⟩,_,_⟩,noOld⟩ := admissible s.1 direct fav
  exact E i prior nf n443 n205 n343 n38 (fun h => h.elim noOld s.2)

private theorem pathConv {x y k o b : Nat} {s : String} (p : Path x k y o b s) :
    Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem meeting {x y z k l o p b e : Nat} {s t : String}
    (a : Path x k z o b s) (d0 : Path y l z p e t) :
    Converges x ↔ Converges y :=
  (pathConv a).trans (pathConv d0).symm

theorem cX (t : Nat) :
    Path (X (c t)) 19 (155+236196*t) 9 623389 "OEOEOEOEOEOEEOEEOEO" := by
  have p : Path 4097 19 155 9 623389 "OEOEOEOEOEOEEOEEOEO" := by unfold Path; decide +kernel
  rw [show X (c t) = 4097+6291456*t by unfold X c; omega]
  exact liftAffine (z:=12) p (by decide) (by decide) t

theorem cY (t : Nat) :
    Path (Y (c t)) 21 (116+177147*t) 8 1332757 "OOEOEEOEEEOEEEOOEEEEO" := by
  have p : Path 36875 21 116 8 1332757 "OOEOEEOEEEOEEEOOEEEEO" := by unfold Path; decide +kernel
  rw [show Y (c t) = 36875+56623104*t by unfold Y c; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

theorem xX (t : Nat) :
    Path (X (x t)) 20 (155+236196*t) 9 1227095 "OOEEEOEOEOEOEEOEEOEO" := by
  have p : Path 8195 20 155 9 1227095 "OOEEEOEOEOEOEEOEEOEO" := by unfold Path; decide +kernel
  rw [show X (x t) = 8195+12582912*t by unfold X x; omega]
  exact liftAffine (z:=12) p (by decide) (by decide) t

theorem xY (t : Nat) :
    Path (Y (x t)) 22 (116+177147*t) 8 2619587 "OEEOOEOEEOEEEEEOOEEEEO" := by
  have p : Path 73757 22 116 8 2619587 "OEEOOEOEEOEEEEEOOEEEEO" := by unfold Path; decide +kernel
  rw [show Y (x t) = 73757+113246208*t by unfold Y x; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

theorem dX (t : Nat) :
    Path (X (d t)) 15 (155+236196*t) 7 16135 "OOEOEEOEOEEOOEE" := by
  have p : Path 2315 15 155 7 16135 "OOEOEEOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show X (d t) = 2315+3538944*t by unfold X d; omega]
  exact liftAffine (z:=108) p (by decide) (by decide) t

theorem dY (t : Nat) :
    Path (Y (d t)) 17 (116+177147*t) 6 14179 "OEEEOOEEEOOEOEEEE" := by
  have p : Path 20837 17 116 6 14179 "OEEEOOEEEOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (d t) = 20837+31850496*t by unfold Y d; omega]
  exact liftAffine (z:=243) p (by decide) (by decide) t

theorem goodX (t : Nat) :
    Path (X (good t)) 22 (44345+177147*t) 10 2394455 "OEOEOEOEOEOEEOEEOEOOEE" := by
  have p : Path 3149825 22 44345 10 2394455 "OEOEOEOEOEOEEOEEOEOOEE" := by unfold Path; decide +kernel
  rw [show X (good t) = 3149825+12582912*t by unfold X good; omega]
  exact liftAffine (z:=3) p (by decide) (by decide) t

theorem goodY (t : Nat) :
    Path (Y (good t)) 22 (44345+177147*t) 8 2381333 "OOEOEEOEEEOEEEOOEEEEEO" := by
  have p : Path 28348427 22 44345 8 2381333 "OOEOEEOEEEOEEEOOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (good t) = 28348427+113246208*t by unfold Y good; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

theorem siblingX (t : Nat) :
    Path (X (sibling t)) 22 (398756+531441*t) 11 9280517 "OEOEOEOEOEOEEOEEOEOOEO" := by
  have p : Path 9441281 22 398756 11 9280517 "OEOEOEOEOEOEEOEEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (sibling t) = 9441281+12582912*t by unfold X sibling; omega]
  exact liftAffine (z:=3) p (by decide) (by decide) t

theorem siblingY (t : Nat) :
    Path (Y (sibling t)) 22 (44306+59049*t) 7 94727 "OOEOEEOEEEOEEEOOEEEEEE" := by
  have p : Path 84971531 22 44306 7 94727 "OOEOEEOEEEOEEEOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (sibling t) = 84971531+113246208*t by unfold Y sibling; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

theorem uX (t : Nat) :
    Path (X (u t)) 7 (398756+531441*t) 4 157 "OOEEOEO" := by
  have p : Path 630131 7 398756 4 157 "OOEEOEO" := by unfold Path; decide +kernel
  rw [show X (u t) = 630131+839808*t by unfold X u; omega]
  exact liftAffine (z:=6561) p (by decide) (by decide) t

theorem uY (t : Nat) :
    Path (Y (u t)) 7 (398755+531441*t) 2 11 "OEEOEEE" := by
  have p : Path 5671181 7 398755 2 11 "OEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (u t) = 5671181+7558272*t by unfold Y u; omega]
  exact liftAffine (z:=59049) p (by decide) (by decide) t

theorem vX (t : Nat) :
    Path (X (v t)) 11 (398755+531441*t) 4 707 "OEEOEOEEEOE" := by
  have p : Path 10082093 11 398755 4 707 "OEEOEOEEEOE" := by unfold Path; decide +kernel
  rw [show X (v t) = 10082093+13436928*t by unfold X v; omega]
  exact liftAffine (z:=6561) p (by decide) (by decide) t

theorem vY (t : Nat) :
    Path (Y (v t)) 11 (1196264+1594323*t) 3 19 "OOOEEEEEEEE" := by
  have p : Path 90738839 11 1196264 3 19 "OOOEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (v t) = 90738839+120932352*t by unfold Y v; omega]
  exact liftAffine (z:=59049) p (by decide) (by decide) t

theorem wX (t : Nat) :
    Path (X (w t)) 23 (1196264+1594323*t) 11 16991407 "OOEEEEOEEEOEOOOEOOOEEEO" := by
  have p : Path 56647715 23 1196264 11 16991407 "OOEEEEOEEEOEOOOEOOOEEEO" := by unfold Path; decide +kernel
  rw [show X (w t) = 56647715+75497472*t by unfold X w; omega]
  exact liftAffine (z:=9) p (by decide) (by decide) t

theorem wY (t : Nat) :
    Path (Y (w t)) 23 (44306+59049*t) 6 6475 "OEEOOOEEOEEEOEEEEEEEEEE" := by
  have p : Path 509829437 23 44306 6 6475 "OEEOOOEEOEEEOEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (w t) = 509829437+679477248*t by unfold Y w; omega]
  exact liftAffine (z:=81) p (by decide) (by decide) t

theorem sourceEquiv (t : Nat) : Transfer (c t) ↔ Transfer (d t) := by
  unfold Transfer
  exact imp_congr (meeting (cX t) (dX t)) (meeting (cY t) (dY t))

theorem bypass (t : Nat) : Transfer (x t) ↔ Transfer (d t) := by
  unfold Transfer
  exact imp_congr (meeting (xX t) (dX t)) (meeting (xY t) (dY t))

theorem clockX (t n : Nat) (h : First (X (c t)) n) :
    ∃ r, First (X (d t)) r ∧ n=r+4 := by
  have eq := (cX t).1.trans (dX t).1.symm
  obtain ⟨r,hr,debit⟩ := A1563Clock.first_meeting h eq (by rw [(cX t).1]; omega)
  exact ⟨r,hr,by omega⟩

theorem clockY (t n : Nat) (h : First (Y (c t)) n) :
    ∃ r, First (Y (d t)) r ∧ n=r+4 := by
  have eq := (cY t).1.trans (dY t).1.symm
  obtain ⟨r,hr,debit⟩ := A1563Clock.first_meeting h eq (by rw [(cY t).1]; omega)
  exact ⟨r,hr,by omega⟩

theorem via771 (E : Exterior) (t : Nat) : Transfer (c t) :=
  (sourceEquiv t).mpr (pointwise E (safe t).1)

theorem direct22 (t : Nat) : Transfer (good t) :=
  (meeting (goodX t) (goodY t)).mp

/-- Only the forward arrows X to Y are used at the three new indices. -/
theorem threeSources (t : Nat) (pu : Transfer (u t)) (pv : Transfer (v t))
    (pw : Transfer (w t)) : Transfer (sibling t) := by
  intro hx
  have yu := pu ((meeting (siblingX t) (uX t)).mp hx)
  have yv := pv ((meeting (uY t) (vX t)).mp yu)
  have yw := pw ((meeting (vY t) (wX t)).mp yv)
  exact (meeting (wY t) (siblingY t)).mp yw

theorem siblingAll (E : Exterior) (t : Nat) : Transfer (sibling t) := by
  obtain ⟨_,su,sv,sw⟩ := safe t
  exact threeSources t (pointwise E su) (pointwise E sv) (pointwise E sw)

theorem coverage (k : Nat) :
    base k = c (k/2) ∨ base k = good (k/4) ∨ base k = sibling (k/4) := by
  unfold base c good sibling
  omega

theorem transferFamily (E : Exterior) (k : Nat) : Transfer (base k) := by
  rcases coverage k with h | h | h
  · rw [h]; exact via771 E _
  · rw [h]; exact direct22 _
  · rw [h]; exact siblingAll E _

theorem transferBlock (E : Exterior) {i : Nat} (h : Block i) : Transfer i := by
  have eq : i = base (i/1048576) := by unfold Block at h; unfold base; omega
  rw [eq]
  exact transferFamily E _

/-- Contract for a later integration. This module never restores the old premise. -/
theorem pays : Pays (Outside (fun i => Block i ∨ (Old i ∨ Added i))) Block := by
  intro e i _ h
  refine transferBlock ?_ h
  apply A11OrderedRestoration.restrictOutside _ e
  intro j hj
  rcases hj with state | old
  · exact Or.inr (Or.inr (Or.inl (support state)))
  · exact Or.inl old

theorem fresh {i : Nat} (hi : Block i) (ter : i%3≠2) (n9 : i%54≠9) :
    Live i ∧ ¬(Old i ∨ Added i) := by
  have phase := support hi
  have cl : Clean i := by
    unfold Clean
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  apply admissible cl
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

theorem witnesses :
    (Live 1365 ∧ ¬(Old 1365 ∨ Added 1365)) ∧
    (Live 1049941 ∧ ¬(Old 1049941 ∨ Added 1049941)) ∧
    (Live 3147093 ∧ ¬(Old 3147093 ∨ Added 3147093)) :=
  ⟨fresh (by unfold Block; decide : Block 1365) (by decide) (by decide),
   fresh (by unfold Block; decide : Block 1049941) (by decide) (by decide),
   fresh (by unfold Block; decide : Block 3147093) (by decide) (by decide)⟩

theorem pending3 : Live 3 ∧ ¬(Block 3 ∨ (Old 3 ∨ Added 3)) := by
  obtain ⟨hl,hn⟩ := CollatzResidualBase0Rank0A1563P28Q37.pending3
  exact ⟨hl,fun h => h.elim (by unfold Block; decide : ¬Block 3) hn⟩

end P53Block1365
