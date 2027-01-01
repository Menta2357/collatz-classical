import DyadicUniversalSignedGap
namespace SignedRationalUniversalDirectV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicSignedOddRunUniformV2 ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicSignedCut19 SignedRationalShadowCycle41V2 SignedRationalShadowCRTV3
set_option maxHeartbeats 1000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pairClass (h : Nat) :
    ∃ k q z : Nat, e h≤k ∧ z<2^q ∧
      ∀ n d H : Nat, (n=4 ∨ n=5) → 0<d →
      3^(m h)*d=1+2^(k+1)*H → H%2^q=z →
      orbit (c (m h) d) (m h+1+k+q)=orbit (x n (m h) d) (m h+1+k+q) := by
  obtain ⟨k,b,K,F⟩ := SignedRationalShadowCycle41V2.uniform h
  obtain ⟨q,z,Z,J⟩ := DyadicUniversalSignedGap.universal b
  refine ⟨k,q,z,K,Z,?_⟩
  intro n d H N D E Hz
  obtain ⟨A,B⟩ := F n d H N D E
  calc
    _=orbit (orbit (c (m h) d) (m h+1+k)) q := orbit_add .. 
    _=orbit H q := by rw [A]
    _=orbit (orbit (x n (m h) d) (m h+1+k)) q := J H _ Hz B
    _=_ := (orbit_add ..).symm
theorem terminal (n h d u l : Nat) (N : n=4 ∨ n=5)
    (U : u+1=2^(n-1)*c (m h) d)
    (M : orbit (c (m h) d) l=orbit (x n (m h) d) l) :
    Converges (u+1) → Converges (3*u+2) := by
  have A : Converges (u+1) ↔ Converges (c (m h) d) := by rw [U]; exact scale _ _
  have B : (3*u+2)+1=2^(n-1)*(3*c (m h) d) := by
    rw [show 3*u+2+1=3*(u+1) by omega,U]
    ac_rfl
  have O := oddBook (3*u+2) (n-1) (3*c (m h) d) B
  have power : 3^(n-1)*3=3^n := by rcases N with rfl|rfl <;> decide
  rw [←Nat.mul_assoc,power] at O
  have J : orbit (3*u+2) (n-1)=x n (m h) d := by unfold x; omega
  have C := converges_shift (3*u+2) (n-1)
  rw [J] at C
  have D := converges_shift (c (m h) d) l
  rw [M] at D
  exact fun hc=>C.mp ((converges_shift (x n (m h) d) l).mp (D.mpr (A.mp hc)))
theorem pay (r : Row) (rm : r∈entries) (t n h b d l : Nat) (N : n=4 ∨ n=5)
    (G : r.e.base.at t+1=2^r.sep*(1+2*(4^(outer h)*b)))
    (U : 3^(outer h)*b+1=2^(n-1)*c (m h) d)
    (M : orbit (c (m h) d) l=orbit (x n (m h) d) l) : Transfer (r.e.root.at t) := by
  let h0:=outer h
  let u:=3^h0*b
  have pay := terminal n h d u l N U M
  have norm := ShadowBurdaAdjacentEvenV2.normalize h0 b
  have L0 := eqConv ⟨2,2⟩ ⟨1,1⟩ 1 0 (by decide +kernel) (4^h0*b)
  have R0 := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) (4^h0*b)
  simp only [Prog.at,Nat.one_mul] at L0 R0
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
  have EL : r.e.base.at t+(2^r.sep+1)=2^r.sep*(2+2*(4^h0*b)) := by
    change r.e.base.at t+1=2^r.sep*(1+2*(4^h0*b)) at G
    rw [show r.e.base.at t+(2^r.sep+1)=(r.e.base.at t+1)+2^r.sep by omega,G,
      show 2+2*(4^h0*b)=(1+2*(4^h0*b))+1 by omega,Nat.mul_add,Nat.mul_one]
    simp only [Nat.mul_add,Nat.mul_one]
  rw [EL] at L
  rw [Nat.one_mul,G] at R
  have LL := L.trans ((scale r.sep _).trans (L0.trans norm.1))
  have RR := R.trans ((scale r.sep _).trans (R0.trans norm.2))
  change Converges (X (r.e.root.at t)) ↔ Converges (1+u) at LL
  change Converges (Y (r.e.root.at t)) ↔ Converges (2+3*u) at RR
  rw [Nat.add_comm 1 u] at LL
  rw [Nat.add_comm 2 (3*u)] at RR
  exact fun hx=>RR.mpr (pay (LL.mp hx))

theorem families (h : Nat) :
    ∃ k q z : Nat, e h≤k ∧ z<2^q ∧
      ∀ r : Row, r∈entries → ∀ n : Nat, (n=4 ∨ n=5) →
      ∃ t0, t0<2^(period r h n k q) ∧ ∀ w : Nat,
      ∃ d b H : Nat, 0<d ∧ b%2=1 ∧
        r.e.base.at (t0+2^(period r h n k q)*w)+1=2^r.sep*(1+2*(4^(outer h)*b)) ∧
        3^(outer h)*b+1=2^(n-1)*c (m h) d ∧
        3^(m h)*d=1+2^(k+1)*H ∧ H%2^q=z ∧
        orbit (c (m h) d) (m h+1+k+q)=orbit (x n (m h) d) (m h+1+k+q) ∧
        Transfer (r.e.root.at (t0+2^(period r h n k q)*w)) := by
  obtain ⟨k,q,z,K,Z,F⟩ := pairClass h
  refine ⟨k,q,z,K,Z,?_⟩
  intro r rm n N
  obtain ⟨t0,lt,J⟩ := uniformCRT r rm h n k q z N Z
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨d,b,H,D,B,G,U,E,Hz⟩ := J w
  have M := F n d H N D E Hz
  exact ⟨d,b,H,D,B,G,U,E,Hz,M,pay r rm _ n h b d _ N G U M⟩
end SignedRationalUniversalDirectV2
