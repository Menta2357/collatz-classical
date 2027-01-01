import ShadowBurdaDirectLowV2
namespace ShadowBurdaDyadicAdjacent
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
structure Row where
  sep : Nat
  e : Entry
def shape (k : Nat) : Shape := ⟨2^k+1,1,1⟩
def entries : List Row := [
  ⟨1,⟨⟨365,2048⟩,⟨1171,6561⟩,false⟩⟩,
  ⟨1,⟨⟨447,2048⟩,⟨4303,19683⟩,false⟩⟩,
  ⟨1,⟨⟨1115,2048⟩,⟨3574,6561⟩,false⟩⟩,
  ⟨1,⟨⟨1271,2048⟩,⟨12223,19683⟩,false⟩⟩,
  ⟨1,⟨⟨1351,2048⟩,⟨4330,6561⟩,false⟩⟩,
  ⟨1,⟨⟨1375,2048⟩,⟨13222,19683⟩,false⟩⟩,
  ⟨1,⟨⟨1399,2048⟩,⟨13453,19683⟩,false⟩⟩,
  ⟨1,⟨⟨1469,2048⟩,⟨4708,6561⟩,false⟩⟩,
  ⟨2,⟨⟨107,2048⟩,⟨345,6561⟩,false⟩⟩,
  ⟨2,⟨⟨905,2048⟩,⟨2901,6561⟩,false⟩⟩,
  ⟨2,⟨⟨951,2048⟩,⟨9147,19683⟩,false⟩⟩,
  ⟨2,⟨⟨965,2048⟩,⟨3093,6561⟩,false⟩⟩,
  ⟨2,⟨⟨1211,2048⟩,⟨3882,6561⟩,false⟩⟩,
  ⟨2,⟨⟨1287,2048⟩,⟨4125,6561⟩,false⟩⟩,
  ⟨2,⟨⟨1565,2048⟩,⟨5016,6561⟩,false⟩⟩,
  ⟨2,⟨⟨1613,2048⟩,⟨15510,19683⟩,false⟩⟩,
  ⟨2,⟨⟨1687,2048⟩,⟨16221,19683⟩,false⟩⟩,
  ⟨2,⟨⟨1805,2048⟩,⟨17355,19683⟩,false⟩⟩,
  ⟨2,⟨⟨1877,2048⟩,⟨6015,6561⟩,false⟩⟩,
  ⟨3,⟨⟨1705,2048⟩,⟨16393,19683⟩,false⟩⟩,
  ⟨4,⟨⟨225,2048⟩,⟨2169,19683⟩,false⟩⟩
]

theorem entryOK : entries.all (fun r => validEntry (shape r.sep) r.e 11 &&
    decide (r.e.swap=false ∧ r.e.root.d=2048 ∧ r.e.base.d%2=1 ∧ 1≤r.sep ∧ r.sep≤4) && check r.e.root.a)=true := by
  decide +kernel
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem scale (k n : Nat) : Converges (2^k*n) ↔ Converges n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have H := eqConv ⟨0,2⟩ ⟨0,1⟩ 1 0 (by decide +kernel) (2^k*n)
    dsimp only [Prog.at] at H
    simp only [Nat.zero_add,Nat.one_mul] at H
    rw [Nat.pow_succ,show 2^k*2*n=2*(2^k*n) by ac_rfl]
    exact H.trans ih
theorem adjacent (k p h c : Nat) (E : p+1=2^h*c) (odd : c%2=1) (ph : (3^h*c)%4=3) :
    Converges (2^k*(2*p+1)) ↔ Converges (2^k*(2*p)) :=
  (scale k (2*p+1)).trans ((ShadowBurdaAdjacentAdaptiveV3.adjacent p h c E odd ph).symm.trans (scale k (2*p)).symm)
theorem transfer (r : Row) (rm : r∈entries) (t p h c : Nat)
    (E : r.e.base.at t+1=2^r.sep*(2*p)) (ent : p+1=2^h*c)
    (odd : c%2=1) (ph : (3^h*c)%4=3) : Transfer (r.e.root.at t) := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨ve,ed⟩,sc⟩ := H
  have sw := (of_decide_eq_true ed).1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp r.e.root) (small (shape r.sep) r.e.base) 11 0 ve.1 t
  have R := eqConv (yp r.e.root) (large (shape r.sep) r.e.base) 11 0 ve.2 t
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (r.e.root.at t)) ↔ Converges (r.e.base.at t+(2^r.sep+1)) at L
  change Converges (Y (r.e.root.at t)) ↔ Converges (1*r.e.base.at t+1) at R
  rw [show r.e.base.at t+(2^r.sep+1)=2^r.sep*(2*p+1) by rw [Nat.mul_add,Nat.mul_one]; omega] at L
  rw [Nat.one_mul,E] at R
  exact fun hx => R.mpr ((adjacent r.sep p h c ent odd ph).mp (L.mp hx))
end ShadowBurdaDyadicAdjacent
