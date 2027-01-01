import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51AdaptiveH6
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
def a (u : Nat) := 2462229857486899+996124179980315787264*u
def c (u : Nat) := 389532457922731+157589958160948396032*u
def d (u : Nat) := 83288029018263+33695156183620386816*u
theorem bookaX (u : Nat) : Path (X (a u)) 15 (493002017058458+199449790797450313728*u) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 7386689572460699 15 493002017058458 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a u) = 7386689572460699+2988372539940947361792*u by unfold X a; omega]
  exact liftAffine (z:=91197892454252544) book (by decide) (by decide) u

theorem bookcX (u : Nat) : Path (X (c u)) 6 (493002017058458+199449790797450313728*u) 3 47 "OOEEEO" := by
  have book : Path 1168597373768195 6 493002017058458 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c u) = 1168597373768195+472769874482845188096*u by unfold X c; omega]
  exact liftAffine (z:=7387029288794456064) book (by decide) (by decide) u

theorem bookcY (u : Nat) : Path (Y (c u)) 56 (1113016328399+450283905890997363*u) 27 37759833101988305 "OEEOOEOEEEOOEEEEOOOOEOEOOEOEOOOEEEOEOOEOEEEOOEEOEOEEOOEE" := by
  have book : Path 10517376363913757 56 1113016328399 27 37759833101988305 "OEEOOEOEEEOOEEEEOOOOEOEOOEOEOOOEEEOEOOEOEEEOOEEOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (c u) = 10517376363913757+4254928870345606692864*u by unfold Y c; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) u

theorem bookdX (u : Nat) : Path (X (d u)) 30 (1113016328399+450283905890997363*u) 14 558605297 "OOOEOEOEOEOOOOOEEEOEEOEEEEEEEO" := by
  have book : Path 249864087054791 30 1113016328399 14 558605297 "OOOEOEOEOEOOOOOEEEOEEOEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (d u) = 249864087054791+101085468550861160448*u by unfold X d; omega]
  exact liftAffine (z:=94143178827) book (by decide) (by decide) u

theorem bookaY (u : Nat) : Path (Y (a u)) 35 (2248776783493121+909769216957750444032*u) 19 242986974697 "OEEEEOOEEEOOOEOEEOOEOOOEEOEOOOOOOEE" := by
  have book : Path 66480206152146293 35 2248776783493121 19 242986974697 "OEEEEOOEEEOOOEOEEOOEOOOEEOEOOOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (a u) = 66480206152146293+26895352859468526256128*u by unfold Y a; omega]
  exact liftAffine (z:=782757789696) book (by decide) (by decide) u

theorem priceC (u : Nat) : NewDown (a u) (c u) :=
  AutoRank.sound weights522 ⟨2462229857486899,996124179980315787264,389532457922731,157589958160948396032⟩ (by decide +kernel) u
theorem priceD (u : Nat) : NewDown (a u) (d u) :=
  AutoRank.sound weights522 ⟨2462229857486899,996124179980315787264,83288029018263,33695156183620386816⟩ (by decide +kernel) u
theorem transferH6 (u : Nat) (hc : Transfer (c u)) (hd : Transfer (d u)) : Transfer (a u) := by
  intro hx
  have hcx := (P53Three.meeting (bookaX u) (bookcX u)).mp hx
  have hdx := (P53Three.meeting (bookcY u) (bookdX u)).mp (hc hcx)
  exact (converges_shift (Y (a u)) 35).mp (by simpa only [(bookaY u).1, show Y (d u) = 2248776783493121+909769216957750444032*u by unfold Y d; omega] using hd hdx)


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=171 ∨ i%2048=151)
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
def AddedH6 (i : Nat) := ∃ u, i=a u
theorem outsideC (u : Nat) : ¬AddedH6 (c u) := by
  rintro ⟨v,h⟩
  have hm := congrArg (fun x : Nat => x%2048) h
  change (c u)%2048 = (a v)%2048 at hm
  unfold c a at hm
  omega
theorem outsideD (u : Nat) : ¬AddedH6 (d u) := by
  rintro ⟨v,h⟩
  have hm := congrArg (fun x : Nat => x%2048) h
  change (d u)%2048 = (a v)%2048 at hm
  unfold d a at hm
  omega
def ResidualH6 : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬AddedH6 i → Transfer i
theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ ResidualH6 := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases h6 : AddedH6 i
    · obtain ⟨u,rfl⟩ := h6
      exact transferH6 u (h _ (liveC u) (keptC u) (outsideC u))
        (h _ (liveD u) (keptD u) (outsideD u))
    · exact h i hi h135 h6
theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ ResidualH6 :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
theorem genuine (u : Nat) : Live (a u) ∧ ¬R107Adaptive.Added135 (a u) ∧ AddedH6 (a u) ∧
   Live (c u) ∧ ¬R107Adaptive.Added135 (c u) ∧ ¬AddedH6 (c u) ∧ NewDown (a u) (c u) ∧
   Live (d u) ∧ ¬R107Adaptive.Added135 (d u) ∧ ¬AddedH6 (d u) ∧ NewDown (a u) (d u) :=
  ⟨liveA u,keptA u,⟨u,rfl⟩,liveC u,keptC u,outsideC u,priceC u,liveD u,keptD u,outsideD u,priceD u⟩
end Nexo51AdaptiveH6
