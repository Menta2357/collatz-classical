import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
import Stress51R15Adaptive
namespace Nexo51R11Total
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384


private theorem liveFromU {i : Nat} (res : i%2048=51 ∨ i%1024=887 ∨ i%2048=1063 ∨ i%2048=1351 ∨ i%2048=1501) (hu : P53Three.U i) : Live i := by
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




private theorem actual {i : Nat} (res : i%2048=51 ∨ i%1024=887 ∨ i%2048=1063 ∨ i%2048=1351 ∨ i%2048=1501)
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
  exact liveFromU res hu

private theorem added135Phase {i : Nat} (h : R107Adaptive.Added135 i) : i%2048=1137 := by
  obtain ⟨t, rfl⟩ := h
  unfold R107Adaptive.index61
  omega
def a (v : Nat) := 61606119475+115964116992*v
def c (v : Nat) := 289104759+544195584*v
def d (v : Nat) := 8663360551+16307453952*v
def b (v : Nat) := 456856903+859963392*v
def f (v : Nat) := 1156419037+2176782336*v
def K (v : Nat) := 617453232+1162261467*v
theorem aX (v : Nat) : Path (X (a v)) 22 (867314279+1632586752*v) 9 748175 "OOEOOOOEOEEEEEEEOEEOEE" := by
  have book : Path 184818358427 22 867314279 9 748175 "OOEOOOOEOEEEEEEEOEEOEE" := by unfold Path; decide +kernel
  rw [show X (a v) = 184818358427+347892350976*v by unfold X a; omega]
  exact liftAffine (z:=82944) book (by decide) (by decide) v
theorem cX (v : Nat) : Path (X (c v)) 0 (867314279+1632586752*v) 0 0 "" := by
  have book : Path 867314279 0 867314279 0 0 "" := by unfold Path; decide +kernel
  rw [show X (c v) = 867314279+1632586752*v by unfold X c; omega]
  exact liftAffine (z:=1632586752) book (by decide) (by decide) v
theorem dX (v : Nat) : Path (X (d v)) 16 (7805828513+14693280768*v) 9 212603 "OOOEEOEEEOEOOOEO" := by
  have book : Path 25990081655 16 7805828513 9 212603 "OOOEEOEEEOEOOOEO" := by unfold Path; decide +kernel
  rw [show X (d v) = 25990081655+48922361856*v by unfold X d; omega]
  exact liftAffine (z:=746496) book (by decide) (by decide) v
theorem cY (v : Nat) : Path (Y (c v)) 0 (7805828513+14693280768*v) 0 0 "" := by
  have book : Path 7805828513 0 7805828513 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (c v) = 7805828513+14693280768*v by unfold Y c; omega]
  exact liftAffine (z:=14693280768) book (by decide) (by decide) v
theorem bX (v : Nat) : Path (X (b v)) 7 (867314279+1632586752*v) 4 121 "OOOEEEO" := by
  have book : Path 1370570711 7 867314279 4 121 "OOOEEEO" := by unfold Path; decide +kernel
  rw [show X (b v) = 1370570711+2579890176*v by unfold X b; omega]
  exact liftAffine (z:=20155392) book (by decide) (by decide) v
theorem fX (v : Nat) : Path (X (f v)) 0 (3469257113+6530347008*v) 0 0 "" := by
  have book : Path 3469257113 0 3469257113 0 0 "" := by unfold Path; decide +kernel
  rw [show X (f v) = 3469257113+6530347008*v by unfold X f; omega]
  exact liftAffine (z:=6530347008) book (by decide) (by decide) v
theorem bY (v : Nat) : Path (Y (b v)) 5 (3469257113+6530347008*v) 2 7 "OEOEE" := by
  have book : Path 12335136401 5 3469257113 2 7 "OEOEE" := by unfold Path; decide +kernel
  rw [show Y (b v) = 12335136401+23219011584*v by unfold Y b; omega]
  exact liftAffine (z:=725594112) book (by decide) (by decide) v
theorem aY (v : Nat) : Path (Y (a v)) 30 (2469812927+4649045868*v) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEE" := by
  have book : Path 1663365225845 30 2469812927 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (a v) = 1663365225845+3131031158784*v by unfold Y a; omega]
  exact liftAffine (z:=2916) book (by decide) (by decide) v
theorem dY (v : Nat) : Path (Y (d v)) 24 (7409438783+13947137604*v) 12 36771551 "OEOEEEOOOEOEOOEOEEEEOEOO" := by
  have book : Path 233910734897 24 7409438783 12 36771551 "OEOEEEOOOEOEOOEOEEEEOEOO" := by unfold Path; decide +kernel
  rw [show Y (d v) = 233910734897+440301256704*v by unfold Y d; omega]
  exact liftAffine (z:=26244) book (by decide) (by decide) v
theorem fY (v : Nat) : Path (Y (f v)) 12 (1852359695+3486784401*v) 5 4103 "OOEEEEEOOEEO" := by
  have book : Path 31223314019 12 1852359695 5 4103 "OOEEEEEOOEEO" := by unfold Path; decide +kernel
  rw [show Y (f v) = 31223314019+58773123072*v by unfold Y f; omega]
  exact liftAffine (z:=14348907) book (by decide) (by decide) v
theorem livea (v : Nat) : Live (a v) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem kepta (v : Nat) : ¬R107Adaptive.Added135 (a v) := by
  intro h; have p := added135Phase h; unfold a at p; omega

theorem livec (v : Nat) : Live (c v) :=
  actual (Or.inr (Or.inl (by unfold c; omega)))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptc (v : Nat) : ¬R107Adaptive.Added135 (c v) := by
  intro h; have p := added135Phase h; unfold c at p; omega
theorem pricec (v : Nat) : NewDown (a v) (c v) :=
  AutoRank.sound weights522 ⟨61606119475,115964116992,289104759,544195584⟩ (by decide +kernel) v
theorem lived (v : Nat) : Live (d v) :=
  actual (Or.inr (Or.inr (Or.inl (by unfold d; omega))))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptd (v : Nat) : ¬R107Adaptive.Added135 (d v) := by
  intro h; have p := added135Phase h; unfold d at p; omega
theorem priced (v : Nat) : NewDown (a v) (d v) :=
  AutoRank.sound weights522 ⟨61606119475,115964116992,8663360551,16307453952⟩ (by decide +kernel) v
theorem liveb (v : Nat) : Live (b v) :=
  actual (Or.inr (Or.inr (Or.inr (Or.inl (by unfold b; omega)))))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptb (v : Nat) : ¬R107Adaptive.Added135 (b v) := by
  intro h; have p := added135Phase h; unfold b at p; omega
theorem priceb (v : Nat) : NewDown (a v) (b v) :=
  AutoRank.sound weights522 ⟨61606119475,115964116992,456856903,859963392⟩ (by decide +kernel) v
theorem flexf (v : Nat) : P53Flex.FlexSafe (f v) :=
  P53Flex.affineFlex _ _ v (by unfold P53Flex.AffineFlex; decide +kernel)
theorem keptf (v : Nat) : ¬R107Adaptive.Added135 (f v) := by
  intro h; have p := added135Phase h; unfold f at p; omega
theorem pricef (v : Nat) : NewDown (a v) (f v) :=
  AutoRank.sound weights522 ⟨61606119475,115964116992,1156419037,2176782336⟩ (by decide +kernel) v
private theorem pathConv {x y k o b : Nat} {s : String} (p : Path x k y o b s) :
    Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem factor (k : Nat) (hk : 0<k) :
    ∃ e u : Nat, 0<u ∧ u%2=1 ∧ k=2^e*u := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k%2=1
    · exact ⟨0,k,hk,h,by simp⟩
    · obtain ⟨e,u,hu,ho,he⟩ := ih (k/2) (by omega) (by omega)
      refine ⟨e+1,u,hu,ho,?_⟩
      rw [Nat.pow_succ, show 2^e*2*u=2*(2^e*u) by ac_rfl]
      omega

private theorem pow3Odd (e : Nat) : (3^e : Nat)%2=1 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]


theorem meetsPrimary (v e u : Nat) (hu : 0<u) (hk : K v=2^e*u)
    (hm : (3^(e+2)*u)%4=3) : Converges (Y (d v)) ↔ Converges (Y (a v)) := by
  have ea : 2469812927+4649045868*v=2^(e+2)*u-1 := by
    have hh : 2^(e+2)*u=4*(2^e*u) := by
      rw [Nat.pow_add, show (2:Nat)^2=4 by decide]; ac_rfl
    unfold K at hk
    omega
  have ed : 7409438783+13947137604*v=3*(2^(e+2)*u-1)+2 := by omega
  have h := Nexo51R15Adaptive.pairMeet (e+2) u hu hm
  have ez : 3*(2469812927+4649045868*v)+2 = 7409438783+13947137604*v := by omega
  rw [←ea, ez] at h
  have hh : Converges (2469812927+4649045868*v) ↔ Converges (7409438783+13947137604*v) := by
    have hc := converges_shift (2469812927+4649045868*v) (e+2+2)
    rw [h] at hc
    exact hc.symm.trans (converges_shift _ _)
  exact (pathConv (dY v)).trans (hh.symm.trans (pathConv (aY v)).symm)

theorem meetsDual (v e u : Nat) (hu : 0<u) (hk : K v=2^e*u)
    (hn : (3^(e+1)*u)%4=3) : Converges (Y (f v)) ↔ Converges (Y (a v)) := by
  have ea : 2469812927+4649045868*v=2^(e+2)*u-1 := by
    have hh : 2^(e+2)*u=4*(2^e*u) := by
      rw [Nat.pow_add, show (2:Nat)^2=4 by decide]; ac_rfl
    unfold K at hk
    omega
  have ef : 1852359695+3486784401*v=2^e*(3*u)-1 := by
    rw [show 2^e*(3*u)=3*(2^e*u) by ac_rfl]
    unfold K at hk
    omega
  have hh : orbit (2469812927+4649045868*v) (e+2+2)=orbit (1852359695+3486784401*v) (e+2) := by
    rw [ea, ef, orbit_add (2^(e+2)*u-1) (e+2) 2, orbit_add (2^e*(3*u)-1) e 2,
      Nexo51R15Adaptive.oddRun (e+2) u hu, Nexo51R15Adaptive.oddRun e (3*u) (by omega)]
    have he : 3^(e+1)*u=3^e*(3*u) := by rw [Nat.pow_succ,Nat.mul_assoc]
    have h3 : 3^(e+2)*u=3*(3^(e+1)*u) := by
      rw [show e+2=e+1+1 by omega, Nat.pow_succ]; ac_rfl
    rw [←he,h3]
    exact (Nexo51R15Adaptive.twoMeet _ hn).symm
  have h : Converges (2469812927+4649045868*v) ↔ Converges (1852359695+3486784401*v) := by
    have hc := converges_shift (2469812927+4649045868*v) (e+2+2)
    rw [hh] at hc
    exact hc.symm.trans (converges_shift _ _)
  exact (pathConv (fY v)).trans (h.symm.trans (pathConv (aY v)).symm)

theorem guards (v : Nat) : ∃ e u : Nat, 0<u ∧ K v=2^e*u ∧
    ((3^(e+2)*u)%4=3 ∨ (3^(e+1)*u)%4=3) := by
  obtain ⟨e,u,hu,ho,hk⟩ := factor (K v) (by unfold K; omega)
  refine ⟨e,u,hu,hk,?_⟩
  have hon : (3^(e+1)*u)%2=1 := by rw [Nat.mul_mod,pow3Odd,ho]
  have h3 : 3^(e+2)*u=3*(3^(e+1)*u) := by
    rw [show e+2=e+1+1 by omega,Nat.pow_succ]; ac_rfl
  rw [h3]
  omega

def Added11 (i : Nat) : Prop := ∃ v, i=a v
def Residual : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬Added11 i → Transfer i
private theorem phase {i : Nat} (h : Added11 i) : i%2048=51 := by
  obtain ⟨v,rfl⟩ := h
  unfold a
  omega

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases hn : Added11 i
    · obtain ⟨v,rfl⟩ := hn
      obtain ⟨e,u,hu,hk,hm|hm⟩ := guards v
      · intro hx
        have cx := (P53Three.meeting (aX v) (cX v)).mp hx
        have cy := h _ (livec v) (keptc v) (fun hh => by have hp := phase hh; unfold c at hp; omega) cx
        have dx := (P53Three.meeting (cY v) (dX v)).mp cy
        exact (meetsPrimary v e u hu hk hm).mp
          (h _ (lived v) (keptd v) (fun hh => by have hp := phase hh; unfold d at hp; omega) dx)
      · intro hx
        have bx := (P53Three.meeting (aX v) (bX v)).mp hx
        have byv := h _ (liveb v) (keptb v) (fun hh => by have hp := phase hh; unfold b at hp; omega) bx
        have fx := (P53Three.meeting (bY v) (fX v)).mp byv
        apply (meetsDual v e u hu hk hm).mp
        have hf : Transfer (f v) := by
          by_cases ng : Fusion701Pruned.NeighborGuard (f v)
          · exact P53Flex.neighborTransfer ng
          by_cases dir : Base0Direct27.Direct (f v)
          · exact Base0Direct27.transfer _ dir
          by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (f v)
          · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
          have lf := liveFromU (i:=f v)
            (Or.inr (Or.inr (Or.inr (Or.inr (by unfold f; omega))))) (P53Flex.uOfFlex (flexf v) ng dir fav)
          exact h _ lf (keptf v) (fun hh => by have hp := phase hh; unfold f at hp; omega)
        exact hf fx
    · exact h i hi h135 hn

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51R11Total
