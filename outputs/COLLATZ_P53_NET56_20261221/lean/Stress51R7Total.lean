import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51R7Total
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=1157 ∨ i%2048=1929 ∨ i%2048=85 ∨ i%2048=1801)
    (hs : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,h,c,pre,entry,odd,phase⟩
      cases pre <;> try omega
      rename_i q
      have hm : (51+81*q)%16=4 := by omega
      rcases h with _|_|_|k
      · rw [show (2:Nat)^0=1 by decide] at entry
        omega
      · rw [show (2:Nat)^(0+1)=2 by decide] at entry
        omega
      · rw [show (2:Nat)^(0+1+1)=4 by decide] at entry
        rw [show (3:Nat)^(0+1+1)=9 by decide] at phase
        omega
      · have he : 2^(k+1+1+1)*c = 8*(2^k*c) := by
          rw [show k+1+1+1=k+3 by omega, Nat.pow_add, show (2:Nat)^3=8 by decide]
          ac_rfl
        rw [he] at entry
        omega
    · rintro ⟨_,_,_,_,_,rowBank,_,_,_⟩
      cases rowBank <;> unfold A11Favorable.a at res <;> omega
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; omega :
      ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; omega : ¬P53Local49.Target i) ph49




private theorem added135Phase {i : Nat} (h : R107Adaptive.Added135 i) : i%2048=1137 := by
  obtain ⟨t, rfl⟩ := h
  unfold R107Adaptive.index61
  omega
namespace Even
def a (v : Nat) := 18119575603+231928233984*v
def b (v : Nat) := 2149930117+27518828544*v
def f (v : Nat) := 1209335689+15479341056*v
theorem aX (v : Nat) : Path (X (a v)) 27 (645707315+8264970432*v) 13 366786367 "OOEOOOOEOEEEEEEEOEEOEEOOOEO" := by
  have book : Path 54358726811 27 645707315 13 366786367 "OOEOOOOEOEEEEEEEOEEOEEOOOEO" := by unfold Path; decide +kernel
  rw [show X (a v) = 54358726811+695784701952*v by unfold X a; omega]
  exact liftAffine (z:=5184) book (by decide) (by decide) v
theorem bX (v : Nat) : Path (X (b v)) 16 (645707315+8264970432*v) 8 89807 "OEOEEOEOEEOOOOEE" := by
  have book : Path 6449790353 16 645707315 8 89807 "OEOEEOEOEEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (b v) = 6449790353+82556485632*v by unfold X b; omega]
  exact liftAffine (z:=1259712) book (by decide) (by decide) v
theorem bY (v : Nat) : Path (Y (b v)) 18 (1452841456+18596183472*v) 8 74245 "OOEOOOOOEEEEEEEEOE" := by
  have book : Path 58048113179 18 1452841456 8 74245 "OOEOOOOOEEEEEEEEOE" := by unfold Path; decide +kernel
  rw [show Y (b v) = 58048113179+743008370688*v by unfold Y b; omega]
  exact liftAffine (z:=2834352) book (by decide) (by decide) v
theorem fX (v : Nat) : Path (X (f v)) 14 (1452841456+18596183472*v) 8 35395 "OEEOOEOOEOEOOE" := by
  have book : Path 3628007069 14 1452841456 8 35395 "OEEOOEOOEOEOOE" := by unfold Path; decide +kernel
  rw [show X (f v) = 3628007069+46438023168*v by unfold X f; omega]
  exact liftAffine (z:=2834352) book (by decide) (by decide) v
theorem fY (v : Nat) : Path (Y (f v)) 18 (817223318+10460353203*v) 8 43289 "OOOEOEEEEOOOEOEEEE" := by
  have book : Path 32652063623 18 817223318 8 43289 "OOOEOEEEEOOOEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (f v) = 32652063623+417942208512*v by unfold Y f; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) v
theorem aY (v : Nat) : Path (Y (a v)) 33 (817223318+10460353203*v) 15 7803508249 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEEO" := by
  have book : Path 489228541301 33 817223318 15 7803508249 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (a v) = 489228541301+6262062317568*v by unfold Y a; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) v
theorem livea (v : Nat) : Live (a v) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem kepta (v : Nat) : ¬R107Adaptive.Added135 (a v) := by
  intro h; have p := added135Phase h; unfold a at p; omega

theorem liveb (v : Nat) : Live (b v) :=
  actual (Or.inr (Or.inl (by unfold b; omega)))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptb (v : Nat) : ¬R107Adaptive.Added135 (b v) := by
  intro h; have p := added135Phase h; unfold b at p; omega
theorem priceb (v : Nat) : NewDown (a v) (b v) :=
  AutoRank.sound weights522 ⟨18119575603,231928233984,2149930117,27518828544⟩ (by decide +kernel) v
theorem livef (v : Nat) : Live (f v) :=
  actual (Or.inr (Or.inr (Or.inl (by unfold f; omega))))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptf (v : Nat) : ¬R107Adaptive.Added135 (f v) := by
  intro h; have p := added135Phase h; unfold f at p; omega
theorem pricef (v : Nat) : NewDown (a v) (f v) :=
  AutoRank.sound weights522 ⟨18119575603,231928233984,1209335689,15479341056⟩ (by decide +kernel) v
theorem pays (v : Nat) (hb : Transfer (b v)) (hf : Transfer (f v)) : Transfer (a v) := by
  intro hx
  have bx := (P53Three.meeting (aX v) (bX v)).mp hx
  have fx := (P53Three.meeting (bY v) (fX v)).mp (hb bx)
  exact (P53Three.meeting (fY v) (aY v)).mp (hf fx)
end Even

namespace Odd1
def a (v : Nat) := 134083692595+463856467968*v
def b (v : Nat) := 10606229589+36691771392*v
theorem aX (v : Nat) : Path (X (a v)) 15 (26847018650+92876046336*v) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 402251077787 15 26847018650 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a v) = 402251077787+1391569403904*v by unfold X a; omega]
  exact liftAffine (z:=42467328) book (by decide) (by decide) v
theorem bX (v : Nat) : Path (X (b v)) 5 (26847018650+92876046336*v) 3 37 "OEOEO" := by
  have book : Path 31818688769 5 26847018650 3 37 "OEOEO" := by unfold Path; decide +kernel
  rw [show X (b v) = 31818688769+110075314176*v by unfold X b; omega]
  exact liftAffine (z:=3439853568) book (by decide) (by decide) v
theorem bY (v : Nat) : Path (Y (b v)) 24 (3023699960+10460353203*v) 11 13498679 "OOEOEEOEOEEEOEEOOEOEOOEE" := by
  have book : Path 286368198923 24 3023699960 11 13498679 "OOEOEEOEOEEEOEEOOEOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (b v) = 286368198923+990677827584*v by unfold Y b; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) v
theorem aY (v : Nat) : Path (Y (a v)) 34 (3023699960+10460353203*v) 15 12098475545 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEEEO" := by
  have book : Path 3620259700085 34 3023699960 15 12098475545 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (a v) = 3620259700085+12524124635136*v by unfold Y a; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) v
theorem livea (v : Nat) : Live (a v) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem kepta (v : Nat) : ¬R107Adaptive.Added135 (a v) := by
  intro h; have p := added135Phase h; unfold a at p; omega

theorem liveb (v : Nat) : Live (b v) :=
  actual (Or.inr (Or.inr (Or.inr (Or.inl (by unfold b; omega)))))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptb (v : Nat) : ¬R107Adaptive.Added135 (b v) := by
  intro h; have p := added135Phase h; unfold b at p; omega
theorem priceb (v : Nat) : NewDown (a v) (b v) :=
  AutoRank.sound weights522 ⟨134083692595,463856467968,10606229589,36691771392⟩ (by decide +kernel) v
theorem pays (v : Nat) (hb : Transfer (b v)) : Transfer (a v) := by
  intro hx
  have bx := (P53Three.meeting (aX v) (bX v)).mp hx
  exact (P53Three.meeting (bY v) (aY v)).mp (hb bx)
end Odd1

namespace Odd3
def a (v : Nat) := 366011926579+463856467968*v
def b (v : Nat) := 3619014409+4586471424*v
theorem aX (v : Nat) : Path (X (a v)) 22 (5152854503+6530347008*v) 9 748175 "OOEOOOOEOEEEEEEEOEEOEE" := by
  have book : Path 1098035779739 22 5152854503 9 748175 "OOEOOOOEOEEEEEEEOEEOEE" := by unfold Path; decide +kernel
  rw [show X (a v) = 1098035779739+1391569403904*v by unfold X a; omega]
  exact liftAffine (z:=331776) book (by decide) (by decide) v
theorem bX (v : Nat) : Path (X (b v)) 9 (5152854503+6530347008*v) 5 889 "OEEOOEOEO" := by
  have book : Path 10857043229 9 5152854503 5 889 "OEEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (b v) = 10857043229+13759414272*v by unfold X b; omega]
  exact liftAffine (z:=26873856) book (by decide) (by decide) v
theorem bY (v : Nat) : Path (Y (b v)) 21 (2751292187+3486784401*v) 10 1770337 "OOOEOEEOEOEOEEOEEOEEO" := by
  have book : Path 97713389063 21 2751292187 10 1770337 "OOOEOEEOEOEOEEOEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (b v) = 97713389063+123834728448*v by unfold Y b; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) v
theorem aY (v : Nat) : Path (Y (a v)) 34 (2751292187+3486784401*v) 14 1169513651 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEEEE" := by
  have book : Path 9882322017653 34 2751292187 14 1169513651 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (a v) = 9882322017653+12524124635136*v by unfold Y a; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) v
theorem livea (v : Nat) : Live (a v) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem kepta (v : Nat) : ¬R107Adaptive.Added135 (a v) := by
  intro h; have p := added135Phase h; unfold a at p; omega

theorem liveb (v : Nat) : Live (b v) :=
  actual (Or.inr (Or.inr (Or.inr (Or.inr (by unfold b; omega)))))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptb (v : Nat) : ¬R107Adaptive.Added135 (b v) := by
  intro h; have p := added135Phase h; unfold b at p; omega
theorem priceb (v : Nat) : NewDown (a v) (b v) :=
  AutoRank.sound weights522 ⟨366011926579,463856467968,3619014409,4586471424⟩ (by decide +kernel) v
theorem pays (v : Nat) (hb : Transfer (b v)) : Transfer (a v) := by
  intro hx
  have bx := (P53Three.meeting (aX v) (bX v)).mp hx
  exact (P53Three.meeting (bY v) (aY v)).mp (hb bx)
end Odd3


def a (v : Nat) := 18119575603+115964116992*v
def Added7 (i : Nat) : Prop := ∃ v, i=a v
def Residual : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬Added7 i → Transfer i
private theorem phase {i : Nat} (h : Added7 i) : i%2048=51 := by
  obtain ⟨v,rfl⟩ := h
  unfold a
  omega
theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases hn : Added7 i
    · obtain ⟨v,rfl⟩ := hn
      by_cases ev : v%2=0
      · rw [show a v = Even.a (v/2) by unfold a Even.a; omega]
        exact Even.pays _
          (h _ (Even.liveb _) (Even.keptb _) (fun hb => by have hp := phase hb; unfold Even.b at hp; omega))
          (h _ (Even.livef _) (Even.keptf _) (fun hf => by have hp := phase hf; unfold Even.f at hp; omega))
      · by_cases odd1 : v%4=1
        · rw [show a v = Odd1.a (v/4) by unfold a Odd1.a; omega]
          exact Odd1.pays _
            (h _ (Odd1.liveb _) (Odd1.keptb _) (fun hb => by have hp := phase hb; unfold Odd1.b at hp; omega))
        · rw [show a v = Odd3.a (v/4) by unfold a Odd3.a; omega]
          exact Odd3.pays _
            (h _ (Odd3.liveb _) (Odd3.keptb _) (fun hb => by have hp := phase hb; unfold Odd3.b at hp; omega))
    · exact h i hi h135 hn
theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51R7Total
