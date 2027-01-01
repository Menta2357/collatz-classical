import R370Y58Residue6
import NexoConeRestore
namespace NexoY58LocalPay
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def row : Four.Row := ⟨1131099875562376657917,7387029288794456064,134207651250809339781,876488338465357824⟩
theorem checked : AutoRank.check weights522 row = true := by decide
theorem strengthened (w : Nat) :
    4096 * newRank (R370Y58Height.j.at w) < 729 * newRank (R370Y58Height.a.at w) := by
  exact AutoRank.sound weights522 row checked w
theorem strict (w : Nat) :
    newRank (R370Y58Height.j.at w) < newRank (R370Y58Height.a.at w) := by
  have H := strengthened w
  omega
theorem complementPay (x : Nat) (live : LiveNow x) (old : ¬R370Y58ComplementRebase.Prior x)
    (updated : R370Y58ComplementRebase.Updated x)
    (ih : ∀ y, LiveNow y → ¬R370Y58ComplementRebase.Prior y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨h,r,z,hp,hz,g,rfl⟩ := hit
    have H := R370Y58ComplementRebase.sourceRetained (4*r)
    exact R370Y58Complement.transfer h r z hz g (ih _ H.1 (fun t => H.2 (.inl t)) (strict _))
theorem residuePay (x : Nat) (live : LiveNow x) (old : ¬R370Y58ComplementRebase.Updated x)
    (updated : R370Y58Residue6.Updated x)
    (ih : ∀ y, LiveNow y → ¬R370Y58ComplementRebase.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨h,r,hp,g,rfl⟩ := hit
    have H := R370Y58Residue6.sourceRetained (4*r)
    exact R370Y58Residue6.transfer h r g (ih _ H.1 (fun t => H.2 (.inl t)) (strict _))
theorem restoreTwo {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58Residue6.Updated Transfer i) :
    NexoConeRestore.Cone newRank LiveNow R370Y58ComplementRebase.Prior Transfer i :=
  NexoConeRestore.restore complementPay (NexoConeRestore.restore residuePay get)
end NexoY58LocalPay
#print axioms NexoY58LocalPay.checked
#print axioms NexoY58LocalPay.strengthened
#print axioms NexoY58LocalPay.restoreTwo
