import Job99SourceHistory
import Return1414LocalPay
namespace NexoJob99LocalPay
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev O := NexoEvenRest28Uniform.O
abbrev J99 := NexoEvenRest28Uniform.J
theorem retained (w : Nat) (live : LiveNow (J99.at w)) (hist : ¬Joint1001.Candidate (J99.at w)) :
    ¬Job98WholeOddRest28Delta1021.Updated (J99.at w) := by
  change ¬Job98WholeOddRest28Delta1021.Updated (NexoJob99Source.j.at w)
  haveI : NexoFact (LiveNow (NexoJob99Source.j.at w)) := ⟨live⟩
  haveI : NexoFact (¬Joint1001.Candidate (NexoJob99Source.j.at w)) := ⟨hist⟩
  exact (NexoJob99SourceHistory.after98 w).2
theorem payRow (w : Nat)
    (ih : ∀ y, LiveNow y → ¬Job98WholeOddRest28Delta1021.Updated y →
      newRank y < newRank (O.at w) → Transfer y) : Transfer (O.at w) := by
  have good : NexoPaletteHistoricalBridge63.Good O J99 := by decide +kernel
  obtain ⟨hc,hs,hg,hr,h167,h1021⟩ := good
  have Hx := shift_meet (xp O) 28 (xp J99) 0 (by decide +kernel) w
  have Hy := shift_meet (yp J99) 29 (yp O) 57 (by decide +kernel) w
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  have margin : 4096 * newRank (J99.at w) < 729 * newRank (O.at w) :=
    AutoRank.sound weights522 ⟨O.a,O.d,J99.a,J99.d⟩ hr w
  have down : newRank (J99.at w) < newRank (O.at w) := by omega
  have source : Transfer (J99.at w) := by
    apply Q19Exact.port hc hs
    intro i live hist eq
    subst i
    exact ih _ live (retained w live hist) down
  exact fun H => Hy (source (Hx H))
theorem localPay (x : Nat) (_live : LiveNow x) (old : ¬Job98WholeOddRest28Delta1021.Updated x)
    (updated : Job99WholeEvenRest28Delta1021.Updated x)
    (ih : ∀ y, LiveNow y → ¬Job98WholeOddRest28Delta1021.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨w,rfl⟩ := hit.1
    exact payRow w ih
theorem pay100 (x : Nat) (_live : LiveNow x) (old : ¬Job99WholeEvenRest28Delta1021.Updated x)
    (updated : Job100Phase1021Gap6Delta.Updated x)
    (_ih : ∀ y, LiveNow y → ¬Job99WholeEvenRest28Delta1021.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨g,hg,v,rfl⟩:=hit.1
    exact NexoPhase1021Gap6Direct.paid g hg v
theorem restoreFifteen {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58Return1414.Updated Transfer i) :
    NexoConeRestore.Cone newRank LiveNow Job98WholeOddRest28Delta1021.Updated Transfer i :=
  NexoConeRestore.restore localPay (NexoConeRestore.restore pay100 (NexoReturn1414Pay.restoreThirteen get))
end NexoJob99LocalPay
#print axioms NexoJob99LocalPay.retained
#print axioms NexoJob99LocalPay.localPay
#print axioms NexoJob99LocalPay.restoreFifteen
