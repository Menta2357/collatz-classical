import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51Expand205
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384
def a (u : Nat) := 32615090227+1855425871872*u
def c (u : Nat) := 5159809195+293534171136*u
def d (u : Nat) := 918335181+52242776064*u
def z (u : Nat) := 516563539+29386561536*u
theorem bookaX (u : Nat) : Path (X (a u)) 15 (6530383514+371504185344*u) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 97845270683 15 6530383514 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a u) = 97845270683+5566277615616*u by unfold X a; omega]
  exact liftAffine (z:=169869312) book (by decide) (by decide) u
theorem bookcX (u : Nat) : Path (X (c u)) 6 (6530383514+371504185344*u) 3 47 "OOEEEO" := by
  have book : Path 15479427587 6 6530383514 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c u) = 15479427587+880602513408*u by unfold X c; omega]
  exact liftAffine (z:=13759414272) book (by decide) (by decide) u
theorem bookcY (u : Nat) : Path (Y (c u)) 22 (1961327191+111577100832*u) 10 6139099 "OEEOOEOEEEOOEEEEOOEOOE" := by
  have book : Path 139314848285 22 1961327191 10 6139099 "OEEOOEOEEEOOEEEEOOEOOE" := by unfold Path; decide +kernel
  rw [show Y (c u) = 139314848285+7925422620672*u by unfold Y c; omega]
  exact liftAffine (z:=1889568) book (by decide) (by decide) u
theorem bookdX (u : Nat) : Path (X (d u)) 10 (1961327191+111577100832*u) 6 1279 "OEOOOOEEOE" := by
  have book : Path 2755005545 10 1961327191 6 1279 "OEOOOOEEOE" := by unfold Path; decide +kernel
  rw [show X (d u) = 2755005545+156728328192*u by unfold X d; omega]
  exact liftAffine (z:=153055008) book (by decide) (by decide) u
theorem bookdY (u : Nat) : Path (Y (d u)) 6 (10460411680+595077871104*u) 3 31 "OOEEOE" := by
  have book : Path 24795049907 6 10460411680 3 31 "OOEEOE" := by unfold Path; decide +kernel
  rw [show Y (d u) = 24795049907+1410554953728*u by unfold Y d; omega]
  exact liftAffine (z:=22039921152) book (by decide) (by decide) u
theorem bookaY (u : Nat) : Path (Y (a u)) 27 (10460411680+595077871104*u) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by
  have book : Path 880607436149 27 10460411680 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by unfold Path; decide +kernel
  rw [show Y (a u) = 880607436149+50096498540544*u by unfold Y a; omega]
  exact liftAffine (z:=373248) book (by decide) (by decide) u
theorem priceC (u : Nat) : NewDown (a u) (c u) :=
  AutoRank.sound weights522 ⟨32615090227,1855425871872,5159809195,293534171136⟩ (by decide +kernel) u
theorem priceZ (u : Nat) : NewDown (a u) (z u) :=
  AutoRank.sound weights522 ⟨32615090227,1855425871872,516563539,29386561536⟩ (by decide +kernel) u
theorem unfoldD (u : Nat) (hz : Transfer (z u)) : Transfer (d u) := by
  let q := d u / 256
  have ed : d u = Base0A11Cut205.a q := by unfold q d Base0A11Cut205.a; omega
  have ez : z u = Base0A11Cut205.b q := by unfold q z d Base0A11Cut205.b; omega
  rw [ed]
  exact Base0A11Cut205.transferViaB q (by rwa [← ez])
theorem transfer205 (u : Nat) (hc : Transfer (c u)) (hz : Transfer (z u)) : Transfer (a u) := by
  intro hx
  have cx := (P53Three.meeting (bookaX u) (bookcX u)).mp hx
  have dx := (P53Three.meeting (bookcY u) (bookdX u)).mp (hc cx)
  exact (P53Three.meeting (bookdY u) (bookaY u)).mp (unfoldD u hz dx)


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=171 ∨ i%2048=595)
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
      · have hm : (51+81*q)%4=1 := by omega
        rcases h with _|k
        · rw [show (2:Nat)^0=1 by decide] at entry
          rw [show (3:Nat)^0=1 by decide] at phase
          omega
        · have e2 : 2^(k+1)*c = 2*(2^k*c) := by rw [Nat.pow_succ]; ac_rfl
          rw [e2] at entry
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
theorem liveZ (u : Nat) : Live (z u) :=
  actual (Or.inr (Or.inr (by unfold z; omega)))
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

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
def AddedExpand205 (i : Nat) := ∃ u, i=a u
theorem outsideC (u : Nat) : ¬AddedExpand205 (c u) := by
  rintro ⟨v,h⟩
  have hm := congrArg (fun x : Nat => x%2048) h
  change (c u)%2048 = (a v)%2048 at hm
  unfold c a at hm
  omega
theorem outsideZ (u : Nat) : ¬AddedExpand205 (z u) := by
  rintro ⟨v,h⟩
  have hm := congrArg (fun x : Nat => x%2048) h
  change (z u)%2048 = (a v)%2048 at hm
  unfold z a at hm
  omega
def ResidualExpand205 : Prop := ∀ i, Live i → ¬R107Adaptive.Added135 i → ¬AddedExpand205 i → Transfer i
theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ ResidualExpand205 := by
  constructor
  · intro h i hi h135 _
    exact h i hi h135
  · intro h i hi h135
    by_cases h6 : AddedExpand205 i
    · obtain ⟨u,rfl⟩ := h6
      exact transfer205 u (h _ (liveC u) (keptC u) (outsideC u))
        (h _ (liveZ u) (keptZ u) (outsideZ u))
    · exact h i hi h135 h6
theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ ResidualExpand205 :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff
theorem genuine (u : Nat) : Live (a u) ∧ ¬R107Adaptive.Added135 (a u) ∧ AddedExpand205 (a u) ∧
   Live (c u) ∧ ¬R107Adaptive.Added135 (c u) ∧ ¬AddedExpand205 (c u) ∧ NewDown (a u) (c u) ∧
   Live (z u) ∧ ¬R107Adaptive.Added135 (z u) ∧ ¬AddedExpand205 (z u) ∧ NewDown (a u) (z u) :=
  ⟨liveA u,keptA u,⟨u,rfl⟩,liveC u,keptC u,outsideC u,priceC u,liveZ u,keptZ u,outsideZ u,priceZ u⟩
end Nexo51Expand205
