import ShadowBurdaDyadicEvenFamilies
namespace ShadowBurdaDyadicOddPort
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
abbrev bank := ShadowBurdaThreeBank.bank4
def rows := bank.pairs
theorem pairValid (f : PairRow) (fm : f∈rows) : valid bank.shape f=true := by
  have bm : bank∈ShadowBurdaThreeBank.banks := by simp [ShadowBurdaThreeBank.banks]
  have H := List.all_eq_true.mp ShadowBurdaThreeBank.allOK bank bm
  simp only [ShadowBurdaThreeBank.validBank,Bool.and_eq_true] at H
  exact List.all_eq_true.mp H.1.2 f fm
theorem row (t : Nat) (f : PairRow) (fm : f∈rows) (s : Nat) (F : 3*t+2=f.root.at s) :
    Converges (4*t+5) ↔ Converges (4*t+3) := by
  have L := eqConv ⟨5,4⟩ ⟨4,3⟩ 2 0 (by decide +kernel) t
  have R := eqConv ⟨3,4⟩ ⟨8,9⟩ 2 0 (by decide +kernel) t
  dsimp only [Prog.at] at L R
  have H := pairEq bank.shape f (pairValid f fm) s
  change Converges (f.root.at s+2) ↔ Converges (3*f.root.at s+2) at H
  rw [←F,show 3*t+2+2=4+3*t by omega,show 3*(3*t+2)+2=8+9*t by omega] at H
  rw [show 4*t+5=5+4*t by omega,show 4*t+3=3+4*t by omega]
  exact L.trans (H.trans R.symm)
theorem transfer (r : Row) (rm : r∈entries) (n t : Nat)
    (E : r.e.base.at n+1=2^(r.sep-1)*(4*t+3))
    (f : PairRow) (fm : f∈rows) (s : Nat) (F : 3*t+2=f.root.at s) : Transfer (r.e.root.at n) := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨ve,ed⟩,sc⟩ := H
  have sw := (of_decide_eq_true ed).1
  have hk := (of_decide_eq_true ed).2.2.2.1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp r.e.root) (small (shape r.sep) r.e.base) 11 0 ve.1 n
  have R := eqConv (yp r.e.root) (large (shape r.sep) r.e.base) 11 0 ve.2 n
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (r.e.root.at n)) ↔ Converges (r.e.base.at n+(2^r.sep+1)) at L
  change Converges (Y (r.e.root.at n)) ↔ Converges (1*r.e.base.at n+1) at R
  have pow : (2:Nat)^r.sep=2^(r.sep-1)*2 := by rw [←Nat.pow_succ]; congr 1; omega
  have EL : r.e.base.at n+(2^r.sep+1)=2^(r.sep-1)*(4*t+5) := by
    rw [show r.e.base.at n+(2^r.sep+1)=(r.e.base.at n+1)+2^r.sep by omega,E,pow,
      ←Nat.mul_add,show 4*t+3+2=4*t+5 by omega]
  rw [EL] at L
  rw [Nat.one_mul,E] at R
  have P := (scale (r.sep-1) (4*t+5)).trans
    ((row t f fm s F).trans (scale (r.sep-1) (4*t+3)).symm)
  exact fun hx => R.mpr (P.mp (L.mp hx))
end ShadowBurdaDyadicOddPort
