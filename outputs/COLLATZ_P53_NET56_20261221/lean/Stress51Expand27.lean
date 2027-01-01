import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51Expand27
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
def a (u : Nat) := 3624060979+115964116992*u
def c (u : Nat) := 573337771+18345885696*u
def d (u : Nat) := 102041805+3265173504*u
def z (u : Nat) := 57398515+1836660096*u
theorem bookaX (u : Nat) : Path (X (a u)) 15 (725630618+23219011584*u) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 10872182939 15 725630618 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a u) = 10872182939+347892350976*u by unfold X a; omega]
  exact liftAffine (z:=10616832) book (by decide) (by decide) u
theorem bookcX (u : Nat) : Path (X (c u)) 6 (725630618+23219011584*u) 3 47 "OOEEEO" := by
  have book : Path 1720013315 6 725630618 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c u) = 1720013315+55037657088*u by unfold X c; omega]
  exact liftAffine (z:=859963392) book (by decide) (by decide) u
theorem bookcY (u : Nat) : Path (Y (c u)) 22 (653804972+20920706406*u) 11 20514449 "OEEOOEOEEEOOEEEEOOEOOO" := by
  have book : Path 15480119837 22 653804972 11 20514449 "OEEOOEOEEEOOEEEEOOEOOO" := by unfold Path; decide +kernel
  rw [show Y (c u) = 15480119837+495338913792*u by unfold Y c; omega]
  exact liftAffine (z:=118098) book (by decide) (by decide) u
theorem bookdX (u : Nat) : Path (X (d u)) 10 (653804972+20920706406*u) 7 4349 "OEOOOOEEOO" := by
  have book : Path 306125417 10 653804972 7 4349 "OEOOOOEEOO" := by unfold Path; decide +kernel
  rw [show X (d u) = 306125417+9795520512*u by unfold X d; omega]
  exact liftAffine (z:=9565938) book (by decide) (by decide) u
theorem bookdY (u : Nat) : Path (Y (d u)) 6 (1162319944+37192366944*u) 3 31 "OOEEOE" := by
  have book : Path 2755128755 6 1162319944 3 31 "OOEEOE" := by unfold Path; decide +kernel
  rw [show Y (d u) = 2755128755+88159684608*u by unfold Y d; omega]
  exact liftAffine (z:=1377495072) book (by decide) (by decide) u
theorem bookaY (u : Nat) : Path (Y (a u)) 27 (1162319944+37192366944*u) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by
  have book : Path 97849646453 27 1162319944 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by unfold Path; decide +kernel
  rw [show Y (a u) = 97849646453+3131031158784*u by unfold Y a; omega]
  exact liftAffine (z:=23328) book (by decide) (by decide) u
theorem priceC (u : Nat) : NewDown (a u) (c u) :=
  AutoRank.sound weights522 ⟨3624060979,115964116992,573337771,18345885696⟩ (by decide +kernel) u
theorem priceZ (u : Nat) : NewDown (a u) (z u) :=
  AutoRank.sound weights522 ⟨3624060979,115964116992,57398515,1836660096⟩ (by decide +kernel) u
theorem unfoldD (u : Nat) (hz : Transfer (z u)) : Transfer (d u) := by
  let q := d u / 256
  have ed : d u = Base0A11Cut205.a q := by unfold q d Base0A11Cut205.a; omega
  have ez : z u = Base0A11Cut205.b q := by unfold q z d Base0A11Cut205.b; omega
  rw [ed]
  exact Base0A11Cut205.transferViaB q (by rwa [← ez])
theorem transfer27 (u : Nat) (hc : Transfer (c u)) (hz : Transfer (z u)) : Transfer (a u) := by
  intro hx
  have cx := (P53Three.meeting (bookaX u) (bookcX u)).mp hx
  have dx := (P53Three.meeting (bookcY u) (bookdX u)).mp (hc cx)
  exact (P53Three.meeting (bookdY u) (bookaY u)).mp (unfoldD u hz dx)


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=171 ∨ i%256=115)
    (hs : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,h,c,pre,entry,odd,phase⟩
      cases pre <;> try omega
      rename_i q
      by_cases rr : (19+32*q)%2048=51
      · have hm : (51+81*q)%16=4 := by omega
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
      · have hm : (51+81*q)%8=6 := by omega
        rcases h with _|_|k
        · rw [show (2:Nat)^0=1 by decide] at entry
          omega
        · rw [show (2:Nat)^(0+1)=2 by decide] at entry
          rw [show (3:Nat)^(0+1)=3 by decide] at phase
          omega
        · have e4 : 2^(k+1+1)*c = 4*(2^k*c) := by
            rw [show k+1+1=k+2 by omega, Nat.pow_add, show (2:Nat)^2=4 by decide]
            ac_rfl
          rw [e4] at entry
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
theorem keptA (u : Nat) : ¬R107Adaptive.Added135 (a u) := by
  intro h; have p := added135Phase h; unfold a at p; omega
theorem keptC (u : Nat) : ¬R107Adaptive.Added135 (c u) := by
  intro h; have p := added135Phase h; unfold c at p; omega
theorem keptZ (u : Nat) : ¬R107Adaptive.Added135 (z u) := by
  intro h; have p := added135Phase h; unfold z at p; omega
def Added27 (i : Nat) := ∃ u, i=a u
theorem outsideC (u : Nat) : ¬Added27 (c u) := by
  rintro ⟨v,h⟩
  have hm := congrArg (fun x : Nat => x%2048) h
  change (c u)%2048 = (a v)%2048 at hm
  unfold c a at hm
  omega
theorem outsideZ (u : Nat) : ¬Added27 (z u) := by
  rintro ⟨v,h⟩
  have hm := congrArg (fun x : Nat => x%2048) h
  change (z u)%2048 = (a v)%2048 at hm
  unfold z a at hm
  omega

theorem liveA (u : Nat) : Live (a u) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem liveC (u : Nat) : Live (c u) :=
  actual (Or.inr (Or.inl (by unfold c; omega)))
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem liveZodd (u : Nat) (odd : u%2=1) : Live (z u) := by
  let q := u/2
  have eq : z u = 1894058611+3673320192*q := by unfold q z; omega
  rw [eq]
  exact actual (Or.inr (Or.inr (by omega)))
    (P53Three.affineSafe _ _ q (by unfold P53Three.AffineSafe; decide +kernel))

theorem directZeven (u : Nat) (even : u%2=0) : Base0Direct27.Direct (z u) := by
  let q := z u/32
  have eq : z u=19+32*q := by unfold q z; omega
  have phase : (51+81*q)%8=2 := by unfold q z; omega
  let b := (51+81*q)/2
  refine ⟨50+81*q,false,1,b,?_,?_,?_,?_⟩
  · rw [eq]
    exact .r05_19 q
  · rw [show (2:Nat)^1=2 by decide]
    unfold b
    omega
  · unfold b
    omega
  · rw [show (3:Nat)^1=3 by decide]
    unfold b
    omega

def Residual27 : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬Added27 i → Transfer i
theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Residual27 := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases h27 : Added27 i
    · obtain ⟨u,rfl⟩ := h27
      apply transfer27 u (h _ (liveC u) (keptC u) (outsideC u))
      by_cases even : u%2=0
      · exact Base0Direct27.transfer _ (directZeven u even)
      · exact h _ (liveZodd u (by omega)) (keptZ u) (outsideZ u)
    · exact h i hi h135 h27

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Residual27 :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
end Nexo51Expand27

