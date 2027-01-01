import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
import Stress51R15Adaptive
namespace Nexo51R15Total
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%1024=247 ∨ i%2048=1153)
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
abbrev a := Nexo51R15Adaptive.a
abbrev c := Nexo51R15Adaptive.c
abbrev d := Nexo51R15Adaptive.d
def b (v : Nat) := 493178103+544195584*v
def f (v : Nat) := 12469490817+13759414272*v
def K (v : Nat) := 1053301282+1162261467*v
theorem aX (v : Nat) : Path (X (a v)) 22 (1479534311+1632586752*v) 9 748175 "OOEOOOOEOEEEEEEEOEEOEE" := by
  have book : Path 315277990043 22 1479534311 9 748175 "OOEOOOOEOEEEEEEEOEEOEE" := by unfold Path; decide +kernel
  rw [show X (a v) = 315277990043+347892350976*v by unfold X a Nexo51R15Adaptive.a; omega]
  exact liftAffine (z:=82944) book (by decide) (by decide) v
theorem bX (v : Nat) : Path (X (b v)) 0 (1479534311+1632586752*v) 0 0 "" := by
  have book : Path 1479534311 0 1479534311 0 0 "" := by unfold Path; decide +kernel
  rw [show X (b v) = 1479534311+1632586752*v by unfold X b; omega]
  exact liftAffine (z:=1632586752) book (by decide) (by decide) v
theorem bY (v : Nat) : Path (Y (b v)) 0 (13315808801+14693280768*v) 0 0 "" := by
  have book : Path 13315808801 0 13315808801 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (b v) = 13315808801+14693280768*v by unfold Y b; omega]
  exact liftAffine (z:=14693280768) book (by decide) (by decide) v
theorem fX (v : Nat) : Path (X (f v)) 11 (13315808801+14693280768*v) 6 6211 "OEEEOEOOOEO" := by
  have book : Path 37408472453 11 13315808801 6 6211 "OEEEOEOOOEO" := by unfold Path; decide +kernel
  rw [show X (f v) = 37408472453+41278242816*v by unfold X f; omega]
  exact liftAffine (z:=20155392) book (by decide) (by decide) v
theorem fY (v : Nat) : Path (Y (f v)) 21 (9479711537+10460353203*v) 10 229753 "OOOOEOEEEOEOOOOEEEEEE" := by
  have book : Path 336676252079 21 9479711537 10 229753 "OOOOEOEEEOEOOOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (f v) = 336676252079+371504185344*v by unfold Y f; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) v

theorem liveb (v : Nat) : Live (b v) :=
  actual (Or.inr (Or.inl (by unfold b; omega)))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptb (v : Nat) : ¬R107Adaptive.Added135 (b v) := by
  intro h; have p := added135Phase h; unfold b at p; omega
theorem priceb (v : Nat) : NewDown (a v) (b v) :=
  AutoRank.sound weights522 ⟨105092663347,115964116992,493178103,544195584⟩ (by decide +kernel) v
theorem livef (v : Nat) : Live (f v) :=
  actual (Or.inr (Or.inr (by unfold f; omega)))
    (P53Three.affineSafe _ _ v (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptf (v : Nat) : ¬R107Adaptive.Added135 (f v) := by
  intro h; have p := added135Phase h; unfold f at p; omega
theorem pricef (v : Nat) : NewDown (a v) (f v) :=
  AutoRank.sound weights522 ⟨105092663347,115964116992,12469490817,13759414272⟩ (by decide +kernel) v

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

theorem dualMeet (e u : Nat) (hu : 0<u) (hn : (3^(e+2)*u)%4=3) :
    orbit (2^(e+3)*u-1) (e+3+2)=orbit (2^e*(9*u)-1) (e+2) := by
  rw [orbit_add _ (e+3) 2, orbit_add _ e 2,
    Nexo51R15Adaptive.oddRun (e+3) u hu,
    Nexo51R15Adaptive.oddRun e (9*u) (by omega)]
  have he : 3^(e+2)*u=3^e*(9*u) := by
    rw [Nat.pow_add, show (3:Nat)^2=9 by decide, Nat.mul_assoc]
  have h3 : 3^(e+3)*u=3*(3^(e+2)*u) := by
    rw [show e+3=e+2+1 by omega, Nat.pow_succ]
    ac_rfl
  rw [← he,h3]
  exact (Nexo51R15Adaptive.twoMeet _ hn).symm

theorem paysDual (v e u : Nat) (hu : 0<u) (hk : K v=2^e*u)
    (hn : (3^(e+2)*u)%4=3) (hb : Transfer (b v)) (hf : Transfer (f v)) :
    Transfer (a v) := by
  intro hx
  have bx := (P53Three.meeting (aX v) (bX v)).mp hx
  have fx := (P53Three.meeting (bY v) (fX v)).mp (hb bx)
  have fy := (pathConv (fY v)).mp (hf fx)
  apply (pathConv (Nexo51R15Adaptive.aY v)).mpr
  have ea : 8426410255+9298091736*v=2^(e+3)*u-1 := by
    have hh : 2^(e+3)*u=8*(2^e*u) := by
      rw [Nat.pow_add, show (2:Nat)^3=8 by decide]; ac_rfl
    unfold K at hk
    omega
  have ef : 9479711537+10460353203*v=2^e*(9*u)-1 := by
    rw [show 2^e*(9*u)=9*(2^e*u) by ac_rfl]
    unfold K at hk
    omega
  apply (converges_shift _ (e+3+2)).mp
  rw [ea, dualMeet e u hu hn, ← ef]
  exact (converges_shift _ (e+2)).mpr fy

theorem selector (v : Nat) :
    Nexo51R15Adaptive.Guard v ∨ ∃ e u : Nat, 0<u ∧ K v=2^e*u ∧ (3^(e+2)*u)%4=3 := by
  obtain ⟨e,u,hu,ho,hk⟩ := factor (K v) (by unfold K; omega)
  have hon : (3^(e+2)*u)%2=1 := by
    rw [Nat.mul_mod, pow3Odd, ho]
  by_cases hn : (3^(e+2)*u)%4=3
  · exact Or.inr ⟨e,u,hu,hk,hn⟩
  · left
    refine ⟨e+3,u,hu,?_,?_⟩
    · have hh : 2^(e+3)*u=8*(2^e*u) := by
        rw [Nat.pow_add, show (2:Nat)^3=8 by decide]; ac_rfl
      unfold K at hk
      omega
    · have h3 : 3^(e+3)*u=3*(3^(e+2)*u) := by
        rw [show e+3=e+2+1 by omega, Nat.pow_succ]
        ac_rfl
      rw [h3]
      omega

def AddedTotal (i : Nat) : Prop := ∃ v, i=a v
def Residual : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬AddedTotal i → Transfer i

private theorem phase {i : Nat} (h : AddedTotal i) : i%2048=51 := by
  obtain ⟨v,rfl⟩ := h
  unfold a Nexo51R15Adaptive.a
  omega

theorem subsumesAdaptive (i : Nat) (h : Nexo51R15Adaptive.AddedAdaptive i) : AddedTotal i := by
  obtain ⟨v,_,rfl⟩ := h
  exact ⟨v,rfl⟩

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases hn : AddedTotal i
    · obtain ⟨v,rfl⟩ := hn
      rcases selector v with hg | ⟨e,u,hu,hk,hh⟩
      · exact Nexo51R15Adaptive.pays v hg
          (h _ (Nexo51R15Adaptive.livec v) (Nexo51R15Adaptive.keptc v) (fun hc => by
            have hp := phase hc; unfold c Nexo51R15Adaptive.c at hp; omega))
          (h _ (Nexo51R15Adaptive.lived v) (Nexo51R15Adaptive.keptd v) (fun hd => by
            have hp := phase hd; unfold d Nexo51R15Adaptive.d at hp; omega))
      · exact paysDual v e u hu hk hh
          (h _ (liveb v) (keptb v) (fun hb => by have hp := phase hb; unfold b at hp; omega))
          (h _ (livef v) (keptf v) (fun hf => by have hp := phase hf; unfold f at hp; omega))
    · exact h i hi h135 hn

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51R15Total
