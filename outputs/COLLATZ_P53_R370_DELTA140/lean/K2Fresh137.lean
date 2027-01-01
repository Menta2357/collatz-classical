import K2Union120
namespace K2Fresh137
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192

def c : Nat := K2Period.r
def u (t : Nat) := c+4*K2Period.M*t

theorem unit (t : Nat) : u t%4=3 ∧ 1<u t := by
  have a : c%4=3 := by decide +kernel
  have b : 1<c := by decide +kernel
  unfold u
  rw [Nat.mul_assoc]
  omega

theorem ternary (i t : Nat) (E : 9*i+7=2^5335*u t) : i%531441=396415 := by
  have base : (2:Nat)^5335*c%4782969=3567742 := by decide +kernel
  have step : (2:Nat)^5335*(4*K2Period.M)%4782969=0 := by decide +kernel
  have h : (9*i+7)%4782969=3567742 := by
    rw [E,u,Nat.mul_add,←Nat.mul_assoc ((2:Nat)^5335) (4*K2Period.M) t,
        Nat.add_mod,base,Nat.mul_mod _ t,step]
    simp
  clear E base step
  omega

theorem outside92 (i t : Nat) (E : 9*i+7=2^5335*u t) : ¬NexoRest51.Corridor i := by
  rintro ⟨z,h⟩
  have hi : 5336 ≤ K2Period.m0+K2Period.L*z :=
    Nat.le_trans (by decide +kernel : 5336≤K2Period.m0) (Nat.le_add_right _ _)
  have dv : (2:Nat)^5336 ∣ 9*i+7 := by
    unfold K2Origin112.Root at h
    rw [h]
    exact Nat.pow_dvd_pow _ hi
  rw [E,show (2:Nat)^5336=2^5335*2 from Nat.pow_succ _ _] at dv
  obtain ⟨v,hv⟩ := dv
  rw [Nat.mul_assoc] at hv
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(2:Nat))) hv
  clear E h hi hv
  have odd := (unit t).1
  omega


theorem outside120 (i t : Nat) (E : 9*i+7=2^5335*u t) : ¬NexoUnion120.New i := by
  rintro ⟨z,h⟩
  have H := E.symm.trans h
  rw [show (2:Nat)^5336=2^5335*2 from Nat.pow_succ _ _, Nat.mul_assoc] at H
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(2:Nat))) H
  clear E h H
  have odd := (unit t).1
  omega

open K2Fresh108 (dyadic Point separate oldFresh phase notGolden)
theorem fresh (i t : Nat) (E : 9*i+7=2^5335*u t) :
    LiveNow i ∧ ¬K2Union120.Updated i := by
  let v := 2^4815*u t
  have D : 9*i+7=2^520*v := by
    unfold v
    rw [←Nat.mul_assoc,←Nat.pow_add]
    exact E
  have dy := dyadic i v D
  let z : Point := ⟨i,dy,ternary i t E,fun l k => separate i v l k D⟩
  have old : LiveNow i ∧ ¬K2Live438.Updated i := oldFresh z
  have ph : i%2048=1137 := phase z
  have gold := notGolden i ph
  exact ⟨old.1,fun h => h.elim (fun r => r.elim (fun p => p.elim old.2 gold) (outside92 i t E)) (outside120 i t E)⟩
def base : Nat := 2^5335*c/9
def stride : Nat := 2^5337*3^1101
def I (t : Nat) := base + stride*t
theorem book (t : Nat) : 9*I t+7=2^5335*u t := by
  have B : 9*base+7=2^5335*c := by decide +kernel
  have S : 9*stride=2^5335*(4*K2Period.M) := by decide +kernel
  unfold I u
  rw [Nat.mul_add 9, Nat.add_right_comm, B, ←Nat.mul_assoc 9, S,
      Nat.mul_add ((2:Nat)^5335), Nat.mul_assoc ((2:Nat)^5335) (4*K2Period.M)]
theorem root_iff (i t : Nat) : 9*i+7=2^5335*u t ↔ i=I t := by
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<9)
      (Nat.add_right_cancel (h.trans (book t).symm))
  · rintro rfl
    exact book t

theorem exists_root (t : Nat) : ∃! i : Nat, 9*i+7=2^5335*u t :=
  ⟨I t,book t,fun i h => (root_iff i t).mp h⟩
theorem injective : Function.Injective I := by
  intro t s h
  unfold I at h
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<stride) (Nat.add_left_cancel h)

theorem everyFresh (t : Nat) : LiveNow (I t) ∧ ¬K2Union120.Updated (I t) :=
  fresh _ t (book t)
end K2Fresh137
