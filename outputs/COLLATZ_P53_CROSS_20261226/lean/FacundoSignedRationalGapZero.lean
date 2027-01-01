import FacundoBranchBudgetV3
namespace FacundoSignedRationalGapZero
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicSignedOddRunUniformV2 ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicSignedCut19
set_option maxHeartbeats 1500000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
def dd (v : Nat) := 58297+262144*v
theorem pair (n v : Nat) (N : n=4 ∨ n=5) :
    orbit (c 34 (dd v)) 52=orbit (x n 34 (dd v)) 52 := by
  rcases N with rfl|rfl
  · have H := meet_sound ⟨1001534833819647,4503599627370496⟩ 52 ⟨81124321539391406,364791569817010176⟩ 52 (by decide +kernel) v
    have L : c 34 (dd v)=1001534833819647+4503599627370496*v := by unfold c dd; omega
    have R : x 4 34 (dd v)=81124321539391406+364791569817010176*v := by unfold x; rw [L]; omega
    rw [L,R]
    exact H
  · have H := meet_sound ⟨1001534833819647,4503599627370496⟩ 52 ⟨243372964618174220,1094374709451030528⟩ 52 (by decide +kernel) v
    have L : c 34 (dd v)=1001534833819647+4503599627370496*v := by unfold c dd; omega
    have R : x 5 34 (dd v)=243372964618174220+1094374709451030528*v := by unfold x; rw [L]; omega
    rw [L,R]
    exact H
theorem terminal (n v u : Nat) (N : n=4 ∨ n=5)
    (U : u+1=2^(n-1)*c 34 (dd v)) :
    Converges (u+1) → Converges (3*u+2) := by
  have A : Converges (u+1) ↔ Converges (c 34 (dd v)) := by rw [U]; exact scale _ _
  have B : (3*u+2)+1=2^(n-1)*(3*c 34 (dd v)) := by
    rw [show 3*u+2+1=3*(u+1) by omega,U]
    ac_rfl
  have O := oddBook (3*u+2) (n-1) (3*c 34 (dd v)) B
  have power : 3^(n-1)*3=3^n := by rcases N with rfl|rfl <;> decide
  rw [←Nat.mul_assoc,power] at O
  have J : orbit (3*u+2) (n-1)=x n 34 (dd v) := by unfold x; omega
  have C := converges_shift (3*u+2) (n-1)
  rw [J] at C
  have D := converges_shift (c 34 (dd v)) 52
  rw [pair n v N] at D
  exact fun hc=>C.mp ((converges_shift (x n 34 (dd v)) 52).mp (D.mpr (A.mp hc)))
theorem pay (r : Row) (rm : r∈entries) (t n b v : Nat) (N : n=4 ∨ n=5)
    (G : r.e.base.at t+1=2^r.sep*(1+2*(4^68*b)))
    (U : 3^68*b+1=2^(n-1)*c 34 (dd v)) : Transfer (r.e.root.at t) := by
  let h:=68
  let u:=3^h*b
  have pay := terminal n v u N U
  have norm := ShadowBurdaAdjacentEvenV2.normalize h b
  have L0 := eqConv ⟨2,2⟩ ⟨1,1⟩ 1 0 (by decide +kernel) (4^h*b)
  have R0 := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) (4^h*b)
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
  have EL : r.e.base.at t+(2^r.sep+1)=2^r.sep*(2+2*(4^h*b)) := by
    change r.e.base.at t+1=2^r.sep*(1+2*(4^h*b)) at G
    rw [show r.e.base.at t+(2^r.sep+1)=(r.e.base.at t+1)+2^r.sep by omega,G,
      show 2+2*(4^h*b)=(1+2*(4^h*b))+1 by omega,Nat.mul_add,Nat.mul_one]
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
end FacundoSignedRationalGapZero
