import Job101SourceHistory
import Y58LocalPayChain
namespace NexoJob101LocalPay
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open NexoPhase1021Shadow39
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem wholeRetained (t : Nat) : ¬Job100Phase1021Gap6Delta.Updated (NexoJob101Source.j.at t) := by
  rintro (old | ⟨⟨g,hg,v,eq⟩,_,_⟩)
  · exact (NexoJob101SourceHistory.after99 t).2 old
  · have H : NexoPhase1021Gap6Direct.bank.all
        (fun g => decide ((NexoPhase1021Gap6Direct.O g).a % 2048 = 1021 ∧
                           (NexoPhase1021Gap6Direct.O g).d % 2048 = 0)) = true := by decide +kernel
    obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp H g hg)
    have p := NexoJob101Source.jPhase t
    change NexoJob101Source.j.at t = (NexoPhase1021Gap6Direct.O g).at v at eq
    rw [eq] at p
    have q : (NexoPhase1021Gap6Direct.O g).at v % 2048 = 1021 := by
      unfold Prog.at
      rw [Nat.add_mod,Nat.mul_mod,ha,hd]
      simp
    omega
theorem retained (r : Fin 3) (v : Nat) : ¬Job100Phase1021Gap6Delta.Updated ((NexoPhase1021Shadow39.J r.val).at v) := by
  have E : (NexoPhase1021Shadow39.J r.val).at v = NexoJob101Source.j.at (r.val+3*v) := by
    dsimp [NexoPhase1021Shadow39.J,NexoJob101Source.j,Prog.at]; omega
  rw [E]
  exact wholeRetained _
theorem payRow (r : Fin 3) (v : Nat)
    (ih : ∀ y, LiveNow y → ¬Job100Phase1021Gap6Delta.Updated y →
      newRank y < newRank ((O r.val).at v) → Transfer y) : Transfer ((O r.val).at v) := by
  obtain ⟨good,hx,hy⟩ := okAll r
  obtain ⟨hc,hs,hg,hr,h167,h1021⟩ := good
  have Hx := shift_meet (xp (O r.val)) 17 (xp (NexoPhase1021Shadow39.J r.val)) 6 hx v
  have Hy := shift_meet (yp (NexoPhase1021Shadow39.J r.val)) 39 (yp (O r.val)) 50 hy v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  have margin : 4096 * newRank ((NexoPhase1021Shadow39.J r.val).at v) < 729 * newRank ((O r.val).at v) :=
    AutoRank.sound weights522 ⟨(O r.val).a,(O r.val).d,(NexoPhase1021Shadow39.J r.val).a,(NexoPhase1021Shadow39.J r.val).d⟩ hr v
  have down : newRank ((NexoPhase1021Shadow39.J r.val).at v) < newRank ((O r.val).at v) := by omega
  have source : Transfer ((NexoPhase1021Shadow39.J r.val).at v) := by
    apply Q19Exact.port hc hs
    intro i live _ eq
    subst i
    exact ih _ live (retained r v) down
  exact fun H => Hy (source (Hx H))
theorem localPay (x : Nat) (_live : LiveNow x) (old : ¬Job100Phase1021Gap6Delta.Updated x)
    (updated : Job101Phase1021Shadow39Delta.Updated x)
    (ih : ∀ y, LiveNow y → ¬Job100Phase1021Gap6Delta.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · obtain ⟨w,rfl⟩ := hit.1
    let r : Fin 3 := ⟨w%3,Nat.mod_lt _ (by decide)⟩
    have E : (O r.val).at (w/3) = Whole w := by
      change 1125899906841597+1125899906842624*(w%3)+3377699720527872*(w/3)=1125899906841597+1125899906842624*w
      omega
    change Transfer (Whole w)
    change (∀ y, LiveNow y → ¬Job100Phase1021Gap6Delta.Updated y → newRank y < newRank (Whole w) → Transfer y) at ih
    rw [← E] at ih ⊢
    exact payRow r (w/3) ih
theorem pay102 (x : Nat) (_live : LiveNow x) (old : ¬Job101Phase1021Shadow39Delta.Updated x)
    (updated : Job102Phase1021SignedGap6Delta.Updated x)
    (_ih : ∀ y, LiveNow y → ¬Job101Phase1021Shadow39Delta.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · exact Job102Phase1021SignedGap6Delta.direct x hit
theorem pay103 (x : Nat) (_live : LiveNow x) (old : ¬Job102Phase1021SignedGap6Delta.Updated x)
    (updated : Job103Phase1021Gap15Delta.Updated x)
    (_ih : ∀ y, LiveNow y → ¬Job102Phase1021SignedGap6Delta.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · exact Job103Phase1021Gap15Delta.direct x hit
theorem pay104 (x : Nat) (_live : LiveNow x) (old : ¬Job103Phase1021Gap15Delta.Updated x)
    (updated : Job104Phase1021Gap15EvenDelta.Updated x)
    (_ih : ∀ y, LiveNow y → ¬Job103Phase1021Gap15Delta.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · exact Job104Phase1021Gap15EvenDelta.direct x hit
theorem pay105 (x : Nat) (_live : LiveNow x) (old : ¬Job104Phase1021Gap15EvenDelta.Updated x)
    (updated : Job105Phase1021Gap3ProjectionDelta.Updated x)
    (_ih : ∀ y, LiveNow y → ¬Job104Phase1021Gap15EvenDelta.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · exact Job105Phase1021Gap3ProjectionDelta.direct x hit
theorem pay106 (x : Nat) (_live : LiveNow x) (old : ¬Job105Phase1021Gap3ProjectionDelta.Updated x)
    (updated : Job106Phase1021Gap3HeightDelta.Updated x)
    (_ih : ∀ y, LiveNow y → ¬Job105Phase1021Gap3ProjectionDelta.Updated y → newRank y < newRank x → Transfer y) :
    Transfer x := by
  rcases updated with hit | hit
  · exact (old hit).elim
  · exact Job106Phase1021Gap3HeightDelta.direct x hit
theorem restoreTwelve {i : Nat}
    (get : NexoConeRestore.Cone newRank LiveNow R370Y58Residue6.Updated Transfer i) :
    NexoConeRestore.Cone newRank LiveNow Job100Phase1021Gap6Delta.Updated Transfer i :=
  NexoConeRestore.restore localPay
    (NexoConeRestore.restore pay102 (NexoConeRestore.restore pay103
      (NexoConeRestore.restore pay104 (NexoConeRestore.restore pay105
        (NexoConeRestore.restore pay106 (NexoY58LocalPayChain.restoreSix get))))))
end NexoJob101LocalPay
#print axioms NexoJob101LocalPay.retained
#print axioms NexoJob101LocalPay.localPay
#print axioms NexoJob101LocalPay.restoreTwelve
