import ShadowBurdaAdjacentEvenCRTV3
namespace ShadowBurdaRational13
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem normalize (q z u w : Nat) (E : 13*z=4+16^q*u)
    (R : 13*w=4+3^q*u) :
    (Converges z ↔ Converges w) ∧ (Converges (27*z-8) ↔ Converges (27*w-8)) := by
  induction q generalizing z u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at E R
    have H : z=w := by omega
    subst z
    exact ⟨Iff.rfl,Iff.rfl⟩
  | succ q ih =>
    rw [Nat.pow_succ, show 16^q*16*u=16*(16^q*u) by ac_rfl] at E
    let t := z/16
    have S : z=4+16*t := by unfold t; omega
    have U : 13*(1+3*t)=4+16^q*(3*u) := by
      rw [S] at E
      rw [show 16^q*(3*u)=3*(16^q*u) by ac_rfl]
      omega
    have V : 13*w=4+3^q*(3*u) := by
      rw [R,Nat.pow_succ,Nat.mul_assoc]
    have H := ih (1+3*t) (3*u) U V
    have L := eqConv ⟨4,16⟩ ⟨1,3⟩ 4 0 (by decide +kernel) t
    have B := eqConv ⟨100,432⟩ ⟨19,81⟩ 4 0 (by decide +kernel) t
    dsimp only [Prog.at] at L B
    rw [S]
    rw [show 27*(4+16*t)-8=100+432*t by omega]
    rw [show 27*(1+3*t)-8=19+81*t by omega] at H
    exact ⟨L.trans H.1,B.trans H.2⟩

theorem terminal (z : Nat) (H : z%2048=1176 ∨ z%2048=1319) :
    Converges z ↔ Converges (27*z-8) := by
  let t:=z/2048
  rcases H with h|h
  · have E : z=1176+2048*t := by unfold t; omega
    have L := eqConv ⟨1176,2048⟩ ⟨47,81⟩ 11 0 (by decide +kernel) t
    have R := eqConv ⟨31744,55296⟩ ⟨47,81⟩ 11 0 (by decide +kernel) t
    dsimp only [Prog.at] at L R
    rw [E,show 27*(1176+2048*t)-8=31744+55296*t by omega]
    exact L.trans R.symm
  · have E : z=1319+2048*t := by unfold t; omega
    have L := eqConv ⟨1319,2048⟩ ⟨470,729⟩ 11 0 (by decide +kernel) t
    have R := eqConv ⟨35605,55296⟩ ⟨470,729⟩ 11 0 (by decide +kernel) t
    dsimp only [Prog.at] at L R
    rw [E,show 27*(1319+2048*t)-8=35605+55296*t by omega]
    exact L.trans R.symm

structure Row where
  phase : Nat
  root : Prog
  base : Prog
  k : Nat

def entries : List Row := [
  ⟨617,⟨617,32768⟩,⟨124,6561⟩,15⟩,
  ⟨827,⟨11067,32768⟩,⟨739,2187⟩,15⟩,
  ⟨903,⟨4999,32768⟩,⟨334,2187⟩,15⟩,
  ⟨1181,⟨15517,32768⟩,⟨1036,2187⟩,15⟩,
  ⟨1221,⟨3269,32768⟩,⟨655,6561⟩,15⟩,
  ⟨1625,⟨20057,32768⟩,⟨1339,2187⟩,15⟩,
  ⟨1847,⟨10039,32768⟩,⟨6031,19683⟩,15⟩,
  ⟨1913,⟨18297,32768⟩,⟨3664,6561⟩,15⟩,
  ⟨361,⟨4457,8192⟩,⟨397,729⟩,13⟩,
  ⟨857,⟨7001,8192⟩,⟨208,243⟩,13⟩,
  ⟨127,⟨18559,65536⟩,⟨16723,59049⟩,16⟩,
  ⟨551,⟨29223,65536⟩,⟨2926,6561⟩,16⟩,
  ⟨1301,⟨50453,65536⟩,⟨1684,2187⟩,16⟩,
  ⟨1495,⟨62935,65536⟩,⟨6301,6561⟩,16⟩,
  ⟨1849,⟨34617,65536⟩,⟨3466,6561⟩,16⟩,
  ⟨11,⟨11,4096⟩,⟨1,243⟩,12⟩,
  ⟨329,⟨329,4096⟩,⟨59,729⟩,12⟩,
  ⟨997,⟨3045,4096⟩,⟨181,243⟩,12⟩,
  ⟨1419,⟨1419,4096⟩,⟨253,729⟩,12⟩,
  ⟨1773,⟨1773,4096⟩,⟨316,729⟩,12⟩,
  ⟨633,⟨162425,262144⟩,⟨12196,19683⟩,18⟩,
  ⟨661,⟨109205,262144⟩,⟨8200,19683⟩,18⟩,
  ⟨1973,⟨87989,262144⟩,⟨6607,19683⟩,18⟩,
  ⟨261,⟨657669,1048576⟩,⟨37036,59049⟩,20⟩,
  ⟨1449,⟨259497,1048576⟩,⟨43840,177147⟩,20⟩,
  ⟨235,⟨121067,131072⟩,⟨18181,19683⟩,17⟩,
  ⟨649,⟨27273,131072⟩,⟨4096,19683⟩,17⟩,
  ⟨693,⟨66229,131072⟩,⟨9946,19683⟩,17⟩,
  ⟨885,⟨52085,131072⟩,⟨7822,19683⟩,17⟩,
  ⟨1047,⟨82967,131072⟩,⟨37378,59049⟩,17⟩,
  ⟨1165,⟨95373,131072⟩,⟨42967,59049⟩,17⟩,
  ⟨1721,⟨67257,131072⟩,⟨3367,6561⟩,17⟩,
  ⟨229,⟨2277,8192⟩,⟨203,729⟩,13⟩,
  ⟨715,⟨715,8192⟩,⟨64,729⟩,13⟩,
  ⟨1633,⟨1633,16384⟩,⟨73,729⟩,14⟩,
  ⟨501,⟨12789,16384⟩,⟨5122,6561⟩,14⟩,
  ⟨1159,⟨11399,16384⟩,⟨1522,2187⟩,14⟩,
  ⟨1709,⟨1709,16384⟩,⟨685,6561⟩,14⟩,
  ⟨1433,⟨849305,2097152⟩,⟨23914,59049⟩,21⟩,
  ⟨1761,⟨52961,2097152⟩,⟨4474,177147⟩,21⟩,
  ⟨421,⟨2451877,8388608⟩,⟨51778,177147⟩,23⟩,
  ⟨657,⟨7457425,8388608⟩,⟨157483,177147⟩,23⟩,
  ⟨1067,⟨1067,2048⟩,⟨127,243⟩,11⟩,
  ⟨1189,⟨367781,1048576⟩,⟨6904,19683⟩,20⟩,
  ⟨581,⟨156229,524288⟩,⟨17596,59049⟩,19⟩,
  ⟨897,⟨1864577,4194304⟩,⟨78751,177147⟩,22⟩]
def large (p : Prog) : Prog := ⟨27*p.a-8,27*p.d⟩
def entryOK (e : Row) : Bool :=
  meet (xp e.root) e.k e.base 0 &&
  meet (yp e.root) e.k (large e.base) 0 &&
  decide (0<e.base.a ∧ e.base.d%2=1 ∧ e.root.a%2048=e.phase ∧ e.root.d%2048=0) &&
  ShadowBurdaGenericCheck.check e.phase

theorem checked : entries.all entryOK=true := by decide +kernel
theorem transfer (e : Row) (em : e∈entries) (t q u w : Nat)
    (E : 13*e.base.at t=4+16^q*u) (R : 13*w=4+3^q*u)
    (T : w%2048=1176 ∨ w%2048=1319) : Transfer (e.root.at t) := by
  have H := List.all_eq_true.mp checked e em
  simp only [entryOK,Bool.and_eq_true] at H
  have L := eqConv (xp e.root) e.base e.k 0 H.1.1.1 t
  have RR := eqConv (yp e.root) (large e.base) e.k 0 H.1.1.2 t
  rw [xp_at] at L
  rw [yp_at] at RR
  have P := (of_decide_eq_true H.1.2).1
  have lg : (large e.base).at t=27*(e.base.at t)-8 := by
    simp only [large,Prog.at]
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [lg] at RR
  obtain ⟨a,b⟩:=normalize q (e.base.at t) u w E R
  exact fun hx=>RR.mpr (b.mpr ((terminal w T).mp (a.mp (L.mp hx))))
end ShadowBurdaRational13
