import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51Shadow
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
def a (u : Nat) := 79725512755+115964116992*u
def c (u : Nat) := 12612825259+18345885696*u
def d (u : Nat) := 2244811917+3265173504*u
theorem bookaX (u : Nat) : Path (X (a u)) 15 (15963106970+23219011584*u) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 239176538267 15 15963106970 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a u) = 239176538267+347892350976*u by unfold X a; omega]
  exact liftAffine (z:=10616832) book (by decide) (by decide) u
theorem bookcX (u : Nat) : Path (X (c u)) 6 (15963106970+23219011584*u) 3 47 "OOEEEO" := by
  have book : Path 37838475779 6 15963106970 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c u) = 37838475779+55037657088*u by unfold X c; omega]
  exact liftAffine (z:=859963392) book (by decide) (by decide) u
theorem bookcY (u : Nat) : Path (Y (c u)) 22 (14383018550+20920706406*u) 11 16582289 "OEEOOEOEEEOOEEEEOOOOEO" := by
  have book : Path 340546282013 22 14383018550 11 16582289 "OEEOOEOEEEOOEEEEOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (c u) = 340546282013+495338913792*u by unfold Y c; omega]
  exact liftAffine (z:=118098) book (by decide) (by decide) u
theorem bookdX (u : Nat) : Path (X (d u)) 10 (14383018550+20920706406*u) 7 3389 "OEOOOOOOEE" := by
  have book : Path 6734435753 10 14383018550 7 3389 "OEOOOOOOEE" := by unfold Path; decide +kernel
  rw [show X (d u) = 6734435753+9795520512*u by unfold X d; omega]
  exact liftAffine (z:=9565938) book (by decide) (by decide) u
theorem bookdY (u : Nat) : Path (Y (d u)) 6 (25569810751+37192366944*u) 3 31 "OOEEOE" := by
  have book : Path 60609921779 6 25569810751 3 31 "OOEEOE" := by unfold Path; decide +kernel
  rw [show Y (d u) = 60609921779+88159684608*u by unfold Y d; omega]
  exact liftAffine (z:=1377495072) book (by decide) (by decide) u
theorem bookaY (u : Nat) : Path (Y (a u)) 27 (25569810751+37192366944*u) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by
  have book : Path 2152588844405 27 25569810751 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by unfold Path; decide +kernel
  rw [show Y (a u) = 2152588844405+3131031158784*u by unfold Y a; omega]
  exact liftAffine (z:=23328) book (by decide) (by decide) u
theorem priceC (u : Nat) : NewDown (a u) (c u) :=
  AutoRank.sound weights522 ⟨79725512755,115964116992,12612825259,18345885696⟩ (by decide +kernel) u
theorem priceD (u : Nat) : NewDown (a u) (d u) :=
  AutoRank.sound weights522 ⟨79725512755,115964116992,2244811917,3265173504⟩ (by decide +kernel) u
theorem transferShadow (u : Nat) (hc : Transfer (c u)) (hd : Transfer (d u)) : Transfer (a u) := by
  intro hx
  have cx := (P53Three.meeting (bookaX u) (bookcX u)).mp hx
  have dx := (P53Three.meeting (bookcY u) (bookdX u)).mp (hc cx)
  exact (P53Three.meeting (bookdY u) (bookaY u)).mp (hd dx)


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=171 ∨ i%2048=1165)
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



theorem liveA (u : Nat) : Live (a u) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem liveC (u : Nat) : Live (c u) :=
  actual (Or.inr (Or.inl (by unfold c; omega)))
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem liveD (u : Nat) : Live (d u) :=
  actual (Or.inr (Or.inr (by unfold d; omega)))
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

private theorem added135Phase {i : Nat} (h : R107Adaptive.Added135 i) : i%2048=1137 := by
  obtain ⟨t, rfl⟩ := h
  unfold R107Adaptive.index61
  omega
theorem keptA (u : Nat) : ¬R107Adaptive.Added135 (a u) := by
  intro h; have p := added135Phase h; unfold a at p; omega
theorem keptC (u : Nat) : ¬R107Adaptive.Added135 (c u) := by
  intro h; have p := added135Phase h; unfold c at p; omega
theorem keptD (u : Nat) : ¬R107Adaptive.Added135 (d u) := by
  intro h; have p := added135Phase h; unfold d at p; omega
def AddedShadow (i : Nat) := ∃ u, i=a u
theorem outsideC (u : Nat) : ¬AddedShadow (c u) := by
  rintro ⟨v,h⟩
  have hm := congrArg (fun x : Nat => x%2048) h
  change (c u)%2048 = (a v)%2048 at hm
  unfold c a at hm
  omega
theorem outsideD (u : Nat) : ¬AddedShadow (d u) := by
  rintro ⟨v,h⟩
  have hm := congrArg (fun x : Nat => x%2048) h
  change (d u)%2048 = (a v)%2048 at hm
  unfold d a at hm
  omega
def ResidualShadow : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬AddedShadow i → Transfer i
theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ ResidualShadow := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases h6 : AddedShadow i
    · obtain ⟨u,rfl⟩ := h6
      exact transferShadow u (h _ (liveC u) (keptC u) (outsideC u))
        (h _ (liveD u) (keptD u) (outsideD u))
    · exact h i hi h135 h6
theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ ResidualShadow :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
theorem genuine (u : Nat) : Live (a u) ∧ ¬R107Adaptive.Added135 (a u) ∧ AddedShadow (a u) ∧
   Live (c u) ∧ ¬R107Adaptive.Added135 (c u) ∧ ¬AddedShadow (c u) ∧ NewDown (a u) (c u) ∧
   Live (d u) ∧ ¬R107Adaptive.Added135 (d u) ∧ ¬AddedShadow (d u) ∧ NewDown (a u) (d u) :=
  ⟨liveA u,keptA u,⟨u,rfl⟩,liveC u,keptC u,outsideC u,priceC u,liveD u,keptD u,outsideD u,priceD u⟩
end Nexo51Shadow
