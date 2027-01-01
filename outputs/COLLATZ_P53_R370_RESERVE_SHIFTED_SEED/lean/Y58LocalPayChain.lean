import Y58LocalPay
namespace NexoY58LocalPayChain
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem heightPay (x : Nat) (live : LiveNow x) (old : ¬R370Y58HeightActive.Prior x)
    (updated : R370Y58HeightActive.Updated x)
    (ih : ∀ y, LiveNow y → ¬R370Y58HeightActive.Prior y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨h,r,hp,g,rfl⟩ := hit
    exact R370Y58Height.transfer h r g
      (ih _ (R370Y58Height.sourceLive (4*r)) (R370Y58HeightActive.sourceRetained (4*r)) (NexoY58LocalPay.strict _))
theorem gapPay (x : Nat) (live : LiveNow x) (old : ¬Gap3PrincipalAfterHeight.Prior x)
    (updated : Gap3PrincipalAfterHeight.Updated x)
    (ih : ∀ y, LiveNow y → ¬Gap3PrincipalAfterHeight.Prior y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · exact NexoPhase1021Gap3PrincipalProjection.whole x hit.1
theorem row232Strict (t : Nat) :
    newRank (R370Y58232.j.at t) < newRank (R370Y58232.a.at t) := by
  have H := NexoY58LocalPay.strict (256*t)
  have ja : R370Y58232.j.at t = R370Y58Height.j.at (256*t) := by
    dsimp [R370Y58232.j,R370Y58Height.j,Prog.at]; omega
  have aa : R370Y58232.a.at t = R370Y58Height.a.at (256*t) := by
    dsimp [R370Y58232.a,R370Y58Height.a,Prog.at]; omega
  rwa [ja,aa]
theorem row232Pay (x : Nat) (live : LiveNow x) (old : ¬R370Y58232Active.Prior x)
    (updated : R370Y58232.Updated R370Y58232Active.Prior x)
    (ih : ∀ y, LiveNow y → ¬R370Y58232Active.Prior y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨t,rfl⟩ := hit
    exact R370Y58232.transfer t
      (ih _ (R370Y58232.sourceLive t) (R370Y58232Active.sourceRetained t) (row232Strict t))
def row58 : Four.Row := ⟨41589053708906265597,630359832643793584128,4934638696906358661,74793671549043867648⟩
theorem checked58 : AutoRank.check weights522 row58 = true := by decide
theorem strict58 (t : Nat) :
    newRank (R370Y58.j.at t) < newRank (R370Y58.a.at t) := by
  have H : 4096 * newRank (R370Y58.j.at t) < 729 * newRank (R370Y58.a.at t) :=
    AutoRank.sound weights522 row58 checked58 t
  omega
theorem row58Pay (x : Nat) (live : LiveNow x) (old : ¬R370Y58Job106.Prior x)
    (updated : R370Y58.Updated R370Y58Job106.Prior x)
    (ih : ∀ y, LiveNow y → ¬R370Y58Job106.Prior y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨t,rfl⟩ := hit
    exact R370Y58.transfer t
      (ih _ (R370Y58.sourceLive t) (R370Y58Job106.sourceRetained t) (strict58 t))
theorem restoreSix {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58Residue6.Updated Transfer i) :
    NexoConeRestore.Cone newRank LiveNow R370Y58Job106.Prior Transfer i :=
  NexoConeRestore.restore row58Pay
    (NexoConeRestore.restore row232Pay
      (NexoConeRestore.restore heightPay
        (NexoConeRestore.restore gapPay (NexoY58LocalPay.restoreTwo get))))
end NexoY58LocalPayChain
#print axioms NexoY58LocalPay.complementPay
#print axioms NexoY58LocalPay.residuePay
#print axioms NexoY58LocalPay.restoreTwo
#print axioms NexoY58LocalPayChain.restoreSix
