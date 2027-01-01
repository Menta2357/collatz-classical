import Shadow17Aux
namespace ShadowLowBridge
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
structure Row where
  i : Nat
  w : Nat
  C : Nat
  p : Nat
  d : Nat
  B : Nat
  W : Nat
  t0 : Nat
  z0 : Nat
  inv : Nat

def Valid (r : Row) : Prop :=
  r.t0<2^r.W ∧ r.B≤2^r.d*r.t0 ∧
  (r.inv*3^r.p)%2^r.W=1 ∧ (r.inv*r.C)%2^r.W=r.t0 ∧
  3^r.p*r.t0=r.C+2^r.W*r.z0 ∧
  meet ⟨2^r.d*r.t0-r.B,2^r.d*2^r.W⟩ (r.W+r.d) ⟨r.z0,3^r.p⟩ 0=true
instance (r : Row) : Decidable (Valid r) := by unfold Valid;infer_instance

theorem fixed (r : Row) (ok : Valid r) (t y : Nat)
    (eq : 3^r.p*t=r.C+2^r.W*y) :
    orbit (2^r.d*t-r.B) (r.W+r.d)=y := by
  obtain ⟨ht,hB,inv,residue,origin,book⟩ := ok
  let M := 2^r.W
  have pm : 0<M := Nat.pow_pos (by decide)
  have he : (3^r.p*t)%M=r.C%M := by rw [eq,Nat.add_mul_mod_self_left]
  have H := congrArg (fun z : Nat => (r.inv*z)%M) he
  change (r.inv*((3^r.p*t)%M))%M=(r.inv*(r.C%M))%M at H
  rw [Nat.mul_mod_mod,Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_mod,inv,Nat.one_mul,Nat.mod_mod,residue] at H
  let v := t/M
  have T : t=r.t0+M*v := by
    have D := Nat.div_add_mod t M
    rw [H] at D
    unfold v
    omega
  have Y : y=r.z0+3^r.p*v := by
    have L := eq
    rw [T,Nat.mul_add,origin,show 3^r.p*(M*v)=M*(3^r.p*v) by ac_rfl] at L
    change r.C+M*r.z0+M*(3^r.p*v)=r.C+M*y at L
    rw [Nat.add_assoc,←Nat.mul_add] at L
    exact (Nat.eq_of_mul_eq_mul_left pm (Nat.add_left_cancel L)).symm
  have X : 2^r.d*t-r.B=(2^r.d*r.t0-r.B)+(2^r.d*M)*v := by
    have L : 2^r.d*t=2^r.d*r.t0+(2^r.d*M)*v := by rw [T,Nat.mul_add,Nat.mul_assoc]
    omega
  have O := meet_sound ⟨2^r.d*r.t0-r.B,2^r.d*M⟩ (r.W+r.d) ⟨r.z0,3^r.p⟩ 0 book v
  dsimp only [Prog.at] at O
  rwa [X,Y]

theorem full (r : Row) (ok : Valid r) (t w y : Nat) (hw : r.W≤w)
    (eq : 3^r.p*t=r.C+2^w*y) : orbit (2^r.d*t-r.B) (w+r.d)=y := by
  have E : w=r.W+(w-r.W) := by omega
  have e : 3^r.p*t=r.C+2^r.W*(2^(w-r.W)*y) := by
    conv at eq => rhs; rw [E,Nat.pow_add,Nat.mul_assoc]
    exact eq
  have H := fixed r ok t (2^(w-r.W)*y) e
  rw [show w+r.d=(r.W+r.d)+(w-r.W) by omega,orbit_add,H,Shadow17Suffix.evenPeel]
end ShadowLowBridge
