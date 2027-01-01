import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51R15
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=171 ∨ i%2048=1165 ∨ i%2048=1449)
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
def a (t : Nat) := 105092663347+8556641551540548460102746636288*t
def c (t : Nat) := 16625987755+1353687432958563330602192338944*t
def d (t : Nat) := 1449+118039224225889612726272*t
theorem aX (t : Nat) : Path (X (a t)) 15 (21042265754+1713260657338181715293399678976*t) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 315277990043 15 21042265754 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a t) = 315277990043+25669924654621645380308239908864*t by unfold X a; omega]
  exact liftAffine (z:=783383931110279705209602048) book (by decide) (by decide) t
theorem cX (t : Nat) : Path (X (c t)) 6 (21042265754+1713260657338181715293399678976*t) 3 47 "OOEEEO" := by
  have book : Path 49877963267 6 21042265754 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c t) = 49877963267+4061062298875689991806577016832*t by unfold X c; omega]
  exact liftAffine (z:=63454098419932656121977765888) book (by decide) (by decide) t
theorem cY (t : Nat) : Path (Y (c t)) 72 (6524+531176509016503257268224*t) 29 427963250461851648089 "OEEOOEOEEEOOEEEEOOEOEEEEOEOEEOEEOEOEOOOEOEEEEOEEOEEOOEOOEEEEOOOOEEEOEEEE" := by
  have book : Path 448901669405 72 6524 29 427963250461851648089 "OEEOOEOEEEOOEEEEOOEOEEEEOEOEEOEEOEOEOOOEOEEEEOEEOEEOOEOOEEEEOOOOEEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (c t) = 448901669405+36549560689881209926259193151488*t by unfold Y c; omega]
  exact liftAffine (z:=7739670528) book (by decide) (by decide) t
theorem dX (t : Nat) : Path (X (d t)) 1 (6524+531176509016503257268224*t) 1 1 "O" := by
  have book : Path 4349 1 6524 1 1 "O" := by unfold Path; decide +kernel
  rw [show X (d t) = 4349+354117672677668838178816*t by unfold X d; omega]
  exact liftAffine (z:=177058836338834419089408) book (by decide) (by decide) t
theorem dY (t : Nat) : Path (Y (d t)) 18 (26453+2153693963075557766310747*t) 11 430211 "OOOEOOOEOEEOEOOOEE" := by
  have book : Path 39143 18 26453 11 430211 "OOOEOOOEOEEOEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (d t) = 39143+3187059054099019543609344*t by unfold Y d; omega]
  exact liftAffine (z:=12157665459056928801) book (by decide) (by decide) t
theorem aY (t : Nat) : Path (Y (a t)) 98 (26453+2153693963075557766310747*t) 45 422383234850314607921256050705 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOOOEEEEEOOEEOOEOOOOEOEOEEOEOEEEEEEOEEOEEEEEOEOEOOOOOOEOOEEEOOEEEEOEO" := by
  have book : Path 2837501910389 98 26453 45 422383234850314607921256050705 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOOOOEEEEEOOEEOOEOOOOEOEOEEOEOEEEEEEOEEOEEEEEOEOEOOOOOOEOOEEEOOEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (a t) = 2837501910389+231029321891594808422774159179776*t by unfold Y a; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t
theorem livea (t : Nat) : Live (a t) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem kepta (t : Nat) : ¬R107Adaptive.Added135 (a t) := by
  intro h; have p := added135Phase h; unfold a at p; omega

theorem livec (t : Nat) : Live (c t) :=
  actual (Or.inr (Or.inl (by unfold c; omega)))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptc (t : Nat) : ¬R107Adaptive.Added135 (c t) := by
  intro h; have p := added135Phase h; unfold c at p; omega
theorem pricec (t : Nat) : NewDown (a t) (c t) :=
  AutoRank.sound weights522 ⟨105092663347,8556641551540548460102746636288,16625987755,1353687432958563330602192338944⟩ (by decide +kernel) t
theorem lived (t : Nat) : Live (d t) :=
  actual (Or.inr (Or.inr (Or.inr (by unfold d; omega))))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptd (t : Nat) : ¬R107Adaptive.Added135 (d t) := by
  intro h; have p := added135Phase h; unfold d at p; omega
theorem priced (t : Nat) : NewDown (a t) (d t) :=
  AutoRank.sound weights522 ⟨105092663347,8556641551540548460102746636288,1449,118039224225889612726272⟩ (by decide +kernel) t

theorem pays (t : Nat) (hc : Transfer (c t)) (hd : Transfer (d t)) : Transfer (a t) := by
  intro hx
  have cx := (P53Three.meeting (aX t) (cX t)).mp hx
  have dx := (P53Three.meeting (cY t) (dX t)).mp (hc cx)
  exact (P53Three.meeting (dY t) (aY t)).mp (hd dx)

def Added15 (i : Nat) : Prop := ∃ t, i=a t

private theorem addedPhase {i : Nat} (h : Added15 i) : i%2048=51 := by
  obtain ⟨t,rfl⟩ := h
  unfold a
  omega

def Residual : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬Added15 i → Transfer i

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases h15 : Added15 i
    · obtain ⟨t,rfl⟩ := h15
      exact pays t
        (h _ (livec t) (keptc t) (fun hc => by have hp := addedPhase hc; unfold c at hp; omega))
        (h _ (lived t) (keptd t) (fun hd => by have hp := addedPhase hd; unfold d at hp; omega))
    · exact h i hi h135 h15

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51R15
