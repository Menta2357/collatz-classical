import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51R31R23Odd
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=2025)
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
namespace R31
def a (v : Nat) := 76101634099+115964116992*v
def b (v : Nat) := 952344553+1451188224*v
theorem aX (v : Nat) : Path (X (a v)) 19 (2857033661+4353564672*v) 8 74629 "OOEOOOOEOEEEEEEEOEE" := by
  have book : Path 228304902299 19 2857033661 8 74629 "OOEOOOOEOEEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show X (a v) = 228304902299+347892350976*v by unfold X a; omega]
  exact liftAffine (z:=663552) book (by decide) (by decide) v
theorem bX (v : Nat) : Path (X (b v)) 0 (2857033661+4353564672*v) 0 0 "" := by
  have book : Path 2857033661 0 2857033661 0 0 "" := by unfold Path; decide +kernel
  rw [show X (b v) = 2857033661+4353564672*v by unfold X b; omega]
  exact liftAffine (z:=4353564672) book (by decide) (by decide) v
theorem bY (v : Nat) : Path (Y (b v)) 13 (6864623237+10460353203*v) 7 3667 "OOOEOOEOEEOEE" := by
  have book : Path 25713302951 13 6864623237 7 3667 "OOOEOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (b v) = 25713302951+39182082048*v by unfold Y b; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) v
theorem aY (v : Nat) : Path (Y (a v)) 32 (6864623237+10460353203*v) 15 5656024601 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEO" := by
  have book : Path 2054744120693 32 6864623237 15 5656024601 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (a v) = 2054744120693+3131031158784*v by unfold Y a; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) v
theorem livea (v : Nat) : Live (a v) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem liveb (v : Nat) : Live (b v) :=
  actual (Or.inr (by unfold b; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptb (v : Nat) : ¬R107Adaptive.Added135 (b v) := by
  intro h; have p := added135Phase h; unfold b at p; omega
theorem priceb (v : Nat) : NewDown (a v) (b v) :=
  AutoRank.sound weights522 ⟨76101634099,115964116992,952344553,1451188224⟩ (by decide +kernel) v
theorem pays (v : Nat) (hb : Transfer (b v)) : Transfer (a v) := by
  intro hx
  have bx := (P53Three.meeting (aX v) (bX v)).mp hx
  exact (P53Three.meeting (bY v) (aY v)).mp (hb bx)
end R31

namespace R23Odd
def a (v : Nat) := 163074721843+231928233984*v
def b (v : Nat) := 2040735721+2902376448*v
theorem aX (v : Nat) : Path (X (a v)) 19 (6122207165+8707129344*v) 8 74629 "OOEOOOOEOEEEEEEEOEE" := by
  have book : Path 489224165531 19 6122207165 8 74629 "OOEOOOOEOEEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show X (a v) = 489224165531+695784701952*v by unfold X a; omega]
  exact liftAffine (z:=1327104) book (by decide) (by decide) v
theorem bX (v : Nat) : Path (X (b v)) 0 (6122207165+8707129344*v) 0 0 "" := by
  have book : Path 6122207165 0 6122207165 0 0 "" := by unfold Path; decide +kernel
  rw [show X (b v) = 6122207165+8707129344*v by unfold X b; omega]
  exact liftAffine (z:=8707129344) book (by decide) (by decide) v
theorem bY (v : Nat) : Path (Y (b v)) 14 (22064832209+31381059609*v) 8 13049 "OOOEOOEOEEOOEE" := by
  have book : Path 55099864487 14 22064832209 8 13049 "OOOEOOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (b v) = 55099864487+78364164096*v by unfold Y b; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) v
theorem aY (v : Nat) : Path (Y (a v)) 33 (22064832209+31381059609*v) 16 18041815627 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOEO" := by
  have book : Path 4403017489781 33 22064832209 16 18041815627 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (a v) = 4403017489781+6262062317568*v by unfold Y a; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) v
theorem livea (v : Nat) : Live (a v) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem liveb (v : Nat) : Live (b v) :=
  actual (Or.inr (by unfold b; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptb (v : Nat) : ¬R107Adaptive.Added135 (b v) := by
  intro h; have p := added135Phase h; unfold b at p; omega
theorem priceb (v : Nat) : NewDown (a v) (b v) :=
  AutoRank.sound weights522 ⟨163074721843,231928233984,2040735721,2902376448⟩ (by decide +kernel) v
theorem pays (v : Nat) (hb : Transfer (b v)) : Transfer (a v) := by
  intro hx
  have bx := (P53Three.meeting (aX v) (bX v)).mp hx
  exact (P53Three.meeting (bY v) (aY v)).mp (hb bx)
end R23Odd


def Added (i : Nat) : Prop := (∃ v, i=R31.a v) ∨ (∃ v, i=R23Odd.a v)
def Residual : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬Added i → Transfer i
private theorem phase {i : Nat} (h : Added i) : i%2048=51 := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · unfold R31.a; omega
  · unfold R23Odd.a; omega

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases hn : Added i
    · rcases hn with ⟨v,rfl⟩ | ⟨v,rfl⟩
      · exact R31.pays v (h _ (R31.liveb v) (R31.keptb v)
          (fun hb => by have hp := phase hb; unfold R31.b at hp; omega))
      · exact R23Odd.pays v (h _ (R23Odd.liveb v) (R23Odd.keptb v)
          (fun hb => by have hp := phase hb; unfold R23Odd.b at hp; omega))
    · exact h i hi h135 hn
theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51R31R23Odd
