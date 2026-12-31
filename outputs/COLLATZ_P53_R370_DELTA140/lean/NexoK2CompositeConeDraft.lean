import K2Composite
import LegacyConeBridge
import Y58LocalPay

namespace NexoK2CompositeConeDraft
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open TerrasClock (orbit)
set_option maxHeartbeats 0
set_option maxRecDepth 65536

abbrev Cone (p : Nat → Prop) (i : Nat) := NexoConeRestore.Cone newRank LiveNow p Transfer i

private theorem restoreOr {p q : Nat → Prop} {i : Nat}
    (pay : ∀ x, q x → Transfer x)
    (get : Cone (fun x => p x ∨ q x) i) : Cone p i := by
  intro x lx px dx
  by_cases qx : q x
  · exact pay x qx
  · exact get x lx (fun h => h.elim px qx) dx

private theorem strictOfDown {i j : Nat} (h : NewDown i j) : newRank j < newRank i := by
  unfold NewDown at h
  omega

-- Reproduce the private AP62 proof using the preserved public source and books.
section AP62
open R370Y58Height
open R370ReserveXVetoAP62 (modulus apA apJ)
private def ap62b (n : Nat) :=
  47761606091152665034+57636339954047662464*((modulus/512)*n)
private def ap62u (n : Nat) :=
  4477650571045562347+5403406870691968356*((modulus/512)*n)
private theorem ap62rForm (n : Nat) :
    R370Y58AP62.r n=386+512*((modulus/512)*n) := by
  unfold R370Y58AP62.r
  rw [←Nat.mul_assoc,show 512*(modulus/512)=modulus by decide +kernel]
private theorem ap62center (n : Nat) :
    center (R370Y58AP62.r n)=4*ap62b n := by
  rw [ap62rForm]
  unfold center ap62b
  omega
theorem ap62Physical (n : Nat) : Transfer (apJ n) → Transfer (apA n) := by
  intro src conv
  change Transfer (j.at (4*R370Y58AP62.r n)) at src
  change Converges (X (a.at (4*R370Y58AP62.r n))) at conv
  change Converges (Y (a.at (4*R370Y58AP62.r n)))
  have hx := (converges_shift (X (a.at (4*R370Y58AP62.r n))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*R370Y58AP62.r n))) 50).mpr
    (src ((converges_shift (X (j.at (4*R370Y58AP62.r n))) 6).mp hx))
  have hit := R370Y58Terminal62.heightMeet 1 (R370Y58AP62.r n) (ap62b n) 5 (ap62u n)
    (ap62center n) (by decide) (by unfold ap62u; omega)
    (by unfold ap62b ap62u; omega) (by unfold ap62u; omega)
  change orbit (Y (a.at (4*R370Y58AP62.r n))) 61 =
    orbit (Y (j.at (4*R370Y58AP62.r n))) 50 at hit
  rw [←hit] at hy
  exact (converges_shift (Y (a.at (4*R370Y58AP62.r n))) 61).mp hy
end AP62

theorem restorePublished {i : Nat}
    (get : Cone K2Composite.Next i) : Cone R370Y58_7046.Updated i := by
  have h1 : Cone R370Async360.Updated i := restoreOr (K2Composite.pay) get
  have h2 : Cone R370GlobalSync160.Updated i := restoreOr (R370Async360.pay) h1
  have h3 : Cone R370Cut149.Updated i := restoreOr (R370GlobalSync160.pay) h2
  have h4 : Cone R370Direct142.Updated i := restoreOr (by
    intro x hit
    obtain ⟨v,rfl,g⟩ := hit
    exact R370Cut149.pay v g) h3
  have h5 : Cone R370O2Band85.Updated i := restoreOr (by
    intro x hit
    obtain ⟨r,rfl⟩ := hit
    exact R370Direct142.pay r) h4
  have h6 : Cone R370O2Bits86.Updated i := NexoConeRestore.restore (by
    intro x _ old hit ih
    rcases hit with h | ⟨r,rfl⟩
    · exact (old h).elim
    · exact R370O2Band85.localPay r (fun j lj oj down =>
        ih j lj (fun hp => oj (.inl hp)) (strictOfDown down))) h5
  have h7 : Cone R370O2Short232.Updated i := NexoConeRestore.restore (by
    intro x _ old hit ih
    rcases hit with h | ⟨r,rfl⟩
    · exact (old h).elim
    · exact R370O2Bits86.localPay r (fun j lj oj down =>
        ih j lj (fun hp => oj (.inl hp)) (strictOfDown down))) h6
  have h8 : Cone R370ShortDelta.Updated i := NexoConeRestore.restore (by
    intro x _ old hit ih
    rcases hit with h | ⟨r,rfl⟩
    · exact (old h).elim
    · exact R370O2Short232.localPay r (fun j lj oj down =>
        ih j lj (fun hp => oj (.inl hp)) (strictOfDown down))) h7
  have h9 : Cone R370Direct64SwapDelta.Updated i := restoreOr (R370ShortDelta.cutTransfer) h8
  have h10 : Cone R370ApJDirect64Cylinder.Updated i := restoreOr (R370Direct64SwapDelta.cutTransfer) h9
  have h11 : Cone R370ReverseM5ApJDirect64.Updated i := restoreOr (R370ApJDirect64Cylinder.cutTransfer) h10
  have h12 : Cone R370Y58ReverseM5Rebased.Updated i := restoreOr (by
    intro x hit
    obtain ⟨n,rfl⟩ := hit
    exact R370ReverseM5ApJDirect64.apJTransfer n) h11
  have h13 : Cone R370Y58AP62.Updated i := NexoConeRestore.restore (by
    intro x _ old hit ih
    rcases hit with h | ⟨n,rfl⟩
    · exact (old h).elim
    · have H := R370Y58ReverseM5Rebased.sourceRetained n
      exact R370Y58ReverseM5.physical n
        (ih _ H.1 (fun hp => H.2 (.inl hp)) (NexoY58LocalPay.strict (4*R370Y58ReverseM5.r n)))) h12
  have h14 : Cone R370ReserveShiftedSeedActive.Updated i := NexoConeRestore.restore (by
    intro x _ old hit ih
    rcases hit with h | ⟨n,rfl⟩
    · exact (old h).elim
    · have H := R370Y58AP62.sourceRetained n
      exact ap62Physical n
        (ih _ H.1 H.2 (NexoY58LocalPay.strict (4*R370Y58AP62.r n)))) h13
  have h15 : Cone R370MidHeightRouterActive.Updated i := NexoConeRestore.restore R370ReserveShiftedSeedActive.localPay h14
  have h16 : Cone R370OddTernaryInverseActive.Updated i := NexoConeRestore.restore R370MidHeightRouterActive.localPay h15
  have h17 : Cone R370Scale2RouterActive.Updated i := NexoConeRestore.restore R370OddTernaryInverseActive.localPay h16
  have h18 : Cone R370232Direct33Active.Updated i := NexoConeRestore.restore R370Scale2RouterActive.localPay h17
  have h19 : Cone R370BurdaQ5.Updated i := NexoConeRestore.restore R370232Direct33Active.localPay h18
  have h20 : Cone R370BurdaStrictJoint.Updated i := NexoConeRestore.restore R370BurdaQ5.localPay h19
  have h21 : Cone R370Anchor7Height63.Updated i := NexoConeRestore.restore R370BurdaStrictJoint.localPay h20
  have h22 : Cone R370Anchor7Height69.Updated i := NexoConeRestore.restore R370Anchor7Height63.localPay h21
  have h23 : Cone R370Anchor7H94.Updated i := NexoConeRestore.restore R370Anchor7Height69.localPay h22
  have h24 : Cone R370Y58_7046.Updated i := NexoConeRestore.restore R370Anchor7H94.localPay h23
  exact h24

theorem getHistorical {i : Nat} (get : Cone K2Composite.Next i) : Rest28Triple.Get i :=
  NexoLegacyConeBridge.getHistorical (restorePublished get)

#print axioms ap62Physical
#print axioms restorePublished
#print axioms getHistorical
end NexoK2CompositeConeDraft
