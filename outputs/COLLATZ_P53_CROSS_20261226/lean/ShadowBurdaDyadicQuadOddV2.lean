import ShadowBurdaDyadicTripleOddNegativeFamilies
namespace ShadowBurdaDyadicQuadOddV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicTripleOddV2 (normalizeTwoCoeff)
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem normalizeFour (u v w z p : Nat)
    (ou : u%2=1) (ov : v%2=1) (ow : w%2=1) (oz : z%2=1)
    (E : 3*u+1=2*v) (F : 3*v+1=2*w) (G : 3*w+1=2*z) (J : 3*z+1=2*p) :
    (Converges u ↔ Converges p) ∧ (Converges (u+16) ↔ Converges (p+81)) := by
  have A := normalizeTwoCoeff 2 0 1 0 u v w 4 (by decide) (by decide) ou ov
    (by simpa using E) (by simpa using F)
  have B := normalizeTwoCoeff 2 0 1 0 w z p 9 (by decide) (by decide) ow oz
    (by simpa using G) (by simpa using J)
  simp only [Nat.pow_zero,Nat.one_mul] at A B
  rw [show 4*(2:Nat)^2=16 by decide,show (9:Nat)*4=36 by decide] at A
  rw [show 9*(2:Nat)^2=36 by decide,show (9:Nat)*9=81 by decide] at B
  change (Converges u ↔ Converges w) ∧ (Converges (u+16) ↔ Converges (w+36)) at A
  change (Converges w ↔ Converges p) ∧ (Converges (w+36) ↔ Converges (p+81)) at B
  exact ⟨A.1.trans B.1,A.2.trans B.2⟩
theorem pair (t : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows)
    (s : Nat) (F : 9*t+3=f.root.at s) : Converges (512*t+277) ↔ Converges (512*t+196) := by
  have L := eqConv ⟨277,512⟩ ⟨10,18⟩ 8 0 (by decide +kernel) t
  have R := eqConv ⟨196,512⟩ ⟨7,18⟩ 8 0 (by decide +kernel) t
  dsimp only [Prog.at] at L R
  have B := ShadowBurdaDyadicSingleOdd.bankPort (9*t+3) f fm s F
  rw [show 2*(9*t+3)+4=10+18*t by omega,show 2*(9*t+3)+1=7+18*t by omega] at B
  rw [show 512*t+277=277+512*t by omega,show 512*t+196=196+512*t by omega]
  exact L.trans (B.trans R.symm)
theorem transfer (r : Row) (rm : r∈entries) (n u v w z p : Nat) (hs : r.sep=4)
    (E0 : r.e.base.at n+1=u) (ou : u%2=1) (ov : v%2=1) (ow : w%2=1) (oz : z%2=1)
    (E : 3*u+1=2*v) (F : 3*v+1=2*w) (G : 3*w+1=2*z) (J : 3*z+1=2*p)
    (pay : Converges (p+81) → Converges p) : Transfer (r.e.root.at n) := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨ve,ed⟩,sc⟩ := H
  have sw := (of_decide_eq_true ed).1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp r.e.root) (small (shape r.sep) r.e.base) 11 0 ve.1 n
  have R := eqConv (yp r.e.root) (large (shape r.sep) r.e.base) 11 0 ve.2 n
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (r.e.root.at n)) ↔ Converges (r.e.base.at n+(2^r.sep+1)) at L
  change Converges (Y (r.e.root.at n)) ↔ Converges (1*r.e.base.at n+1) at R
  rw [show r.e.base.at n+(2^r.sep+1)=(r.e.base.at n+1)+2^r.sep by omega,E0,hs] at L
  rw [Nat.one_mul,E0] at R
  have N := normalizeFour u v w z p ou ov ow oz E F G J
  exact fun hx => R.mpr (N.1.mpr (pay (N.2.mp (L.mp hx))))
end ShadowBurdaDyadicQuadOddV2
