import Front4bMLateCapture

namespace CollatzCharacterBridge.Front4bMLateReprice

open StagedCylinder (Segment compose)
open A2CertifiedLanding (PaidMeeting)
open Front4bMLateCapture (bankSum pricedTransport ruptureBridge lateSuffix)

private theorem transportWindow {R : Nat} (live : 465≤R) :
    32≤R/15+1 ∧ 14*(R/15+1)<R ∧ R<15*(R/15+1) := by
  omega

private theorem originalPrice {N R w : Nat} (high : R<16*N+251) (relation : R=16*w+251) :
    w<N := by omega

private theorem rupturePhase {X R : Nat} (book : 8388608*R=4782969*X+16234477) :
    X%32=11 := by omega

/-- Start a new companion at the first rupture cut. The temporary
transport window is arithmetic; all payment and history refer to N. -/
theorem capture {N R₁ X R₂ Q j S B r a : Nat} (live : 465≤R₁)
    (high : R₁<16*N+251) (phase : R₁%32=11)
    (history : Segment N R₁ j S B)
    (bank : Segment R₁ X (14*r) (22*r) (16234477*bankSum r))
    (rupture : Segment X R₂ 14 23 16234477) (tail : Segment R₂ Q 2 (4+a) 19)
    (strong : 7≤a) :
    ∃ w, w=(R₁-251)/16 ∧ 0<w ∧ w%2=1 ∧ w<N ∧ R₁=16*w+251 ∧
      Segment N Q (j+(14*r+16)) (S+(22*r+(27+a)))
        (3^(14*r+16)*B+2^S*(3^16*(16234477*bankSum r)+2^(22*r)*305493845)) ∧
      Segment w Q (14*r+16) (22*r+(23+a))
        (3^16*(10249337*bankSum r)+2^(22*r)*694388801) ∧ PaidMeeting N := by
  obtain ⟨large,lower,upper⟩ := transportWindow live
  have phaseX := rupturePhase rupture.book
  obtain ⟨w,H,wp,wo,_,ww,hp,ho,xh,auxBank⟩ :=
    pricedTransport large lower upper phase phaseX bank
  have price := originalPrice high ww
  have source : w=(R₁-251)/16 := by clear price; omega
  obtain ⟨J,jp,jo,rel,auxRupture⟩ := ruptureBridge hp ho xh rupture
  have sourceTail := lateSuffix strong jp jo rel tail
  have originalTail : Segment X Q 16 (27+a) 305493845 := by
    simpa only [←Nat.add_assoc,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] using compose rupture tail
  have auxiliaryTail : Segment H Q 16 (23+a) 694388801 := by
    simpa only [←Nat.add_assoc,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd]
      using compose auxRupture sourceTail
  have original := compose history (compose bank originalTail)
  have auxiliary := compose auxBank auxiliaryTail
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint tail.physical,show (2:Nat)=1+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  exact ⟨w,source,wp,wo,price,ww,original,auxiliary,
    ⟨w,Q,_,_,_,_,_,_,wp,wo,price,bits.1,bits.2,original,auxiliary⟩⟩

end CollatzCharacterBridge.Front4bMLateReprice
