import Base0Domain620

/-! A uniform transfer for every w(t). The three auxiliary indices lie
    outside the support of the historical exclusions. They are larger
    than w(t), so the argument uses Outside, not an induction on size. -/
namespace CollatzResidualBase0WholeW
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Regional574 (w)
open Base0Variable620 (Path liftPath)
open Base0Reserve15Witness (Outside)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def i (t : Nat) := 253938 + 294912*t
def j (t : Nat) := 160695 + 186624*t
def c (t : Nat) := 346711330 + 402653184*t
def K (t : Nat) := 4881134 + 5668704*t

theorem start (t : Nat) :
    Path (X (i t)) 2 (X (w t)) 0 0 "EE" := by
  have p : Path 761816 2 190454 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (i t) = 761816 + 2^2*(221184*t) by unfold X i; omega,
      show X (w t) = 190454 + 3^0*(221184*t) by unfold X w; omega]
  exact liftPath p (221184*t)

theorem between (t : Nat) :
    Path (Y (i t)) 7 (X (j t)) 2 22 "EOEEOEE" := by
  have p : Path 6856346 7 482087 2 22 "EOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (i t) = 6856346 + 2^7*(62208*t) by unfold Y i; omega,
      show X (j t) = 482087 + 3^2*(62208*t) by unfold X j; omega]
  exact liftPath p (62208*t)

theorem left (t : Nat) :
    Path (Y (j t)) 3 (K t) 2 7 "OEO" := by
  have p : Path 4338785 3 4881134 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show Y (j t) = 4338785 + 2^3*(629856*t) by unfold Y j; omega,
      show K t = 4881134 + 3^2*(629856*t) by unfold K; omega]
  exact liftPath p (629856*t)

theorem right (t : Nat) :
    Path (X (c t)) 22 (K t) 9 2496200 "EEEOEEOEOOEOEOEOEEOOEE" := by
  have p : Path 1040133992 22 4881134 9 2496200 "EEEOEEOEOOEOEOEOEEOOEE" := by unfold Path; decide +kernel
  rw [show X (c t) = 1040133992 + 2^22*(288*t) by unfold X c; omega,
      show K t = 4881134 + 3^9*(288*t) by unfold K; omega]
  exact liftPath p (288*t)

theorem finish (t : Nat) :
    Path (Y (c t)) 14 (Y (w t)) 1 2 "EOEEEEEEEEEEEE" := by
  have p : Path 9361205930 14 1714088 1 2 "EOEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (c t) = 9361205930 + 2^14*(663552*t) by unfold Y c; omega,
      show Y (w t) = 1714088 + 3^1*(663552*t) by unfold Y w; omega]
  exact liftPath p (663552*t)

theorem usable (base : Outside) {u : Nat}
    (phase : u%8=2 ∨ u%16=7) (ternary : (u+1)%3≠0) : Transfer u := by
  refine base u ?_ ⟨?_,?_,?_⟩ (by omega)
  · rcases phase with p|p
    · exact ⟨2,(u+2)/4,by decide,by omega,by omega⟩
    · exact ⟨0,u+2,by decide,by omega,by omega⟩
  · rintro ⟨m,e⟩; omega
  · rintro ⟨m,e⟩; omega
  · rintro (⟨b,_,_,e,_,_⟩ | ⟨b,_,_,e,_,_⟩) <;> omega

theorem auxiliary (base : Outside) (t : Nat) :
    Transfer (i t) ∧ Transfer (j t) ∧ Transfer (c t) := by
  exact ⟨usable base (Or.inl (by unfold i; omega)) (by unfold i; omega),
         usable base (Or.inr (by unfold j; omega)) (by unfold j; omega),
         usable base (Or.inl (by unfold c; omega)) (by unfold c; omega)⟩

theorem whole (base : Outside) (t : Nat) : Transfer (w t) := by
  obtain ⟨pi,pj,pc⟩ := auxiliary base t
  intro hx
  have xi : Converges (X (i t)) :=
    (converges_shift _ 2).mp (by rwa [(start t).1])
  have xj := (converges_shift _ 7).mpr (pi xi)
  rw [(between t).1] at xj
  have hk := (converges_shift _ 3).mpr (pj xj)
  rw [(left t).1] at hk
  have xc : Converges (X (c t)) :=
    (converges_shift _ 22).mp (by rwa [(right t).1])
  have hy := (converges_shift _ 14).mpr (pc xc)
  rwa [(finish t).1] at hy

abbrev Remaining0 := Outside

theorem remaining_iff :
    CollatzResidualBase0Historical620.Remaining0 ↔ Remaining0 :=
  Base0Domain620.split_remaining.trans
    ⟨And.left,fun base => ⟨base,fun t _ => whole base t⟩⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Historical620.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0WholeW
