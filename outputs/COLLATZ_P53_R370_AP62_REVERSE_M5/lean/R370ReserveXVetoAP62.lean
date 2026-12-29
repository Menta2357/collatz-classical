import R370ReserveXVeto62
import R370Y58Terminal62Fresh

namespace R370ReserveXVetoAP62
open Pruned370 R370ReserveXVeto62
set_option maxHeartbeats 0
set_option maxRecDepth 1048576

private theorem scaleMod (a b M c : Nat) (eq : a%M=b%M) :
    (c*a)%M=(c*b)%M := by
  rw [Nat.mul_mod c a M,Nat.mul_mod c b M,eq]

theorem stepMod (a b D : Nat) (eq : a%(2*D)=b%(2*D)) :
    step a%D=step b%D := by
  have pick := congrArg (fun n : Nat => n%2) eq
  change (a%(2*D))%2=(b%(2*D))%2 at pick
  have dv : 2 ∣ 2*D := ⟨D,rfl⟩
  rw [Nat.mod_mod_of_dvd a dv,Nat.mod_mod_of_dvd b dv] at pick
  have half : ∀ x y, x%(2*D)=y%(2*D) → (x/2)%D=(y/2)%D := by
    intro x y he
    have H := congrArg (fun n : Nat => n/2) he
    change (x%(2*D))/2=(y%(2*D))/2 at H
    simpa only [Nat.mod_mul_right_div_self] using H
  unfold step
  rw [←pick]
  split
  · apply half
    have e3 := scaleMod a b (2*D) 3 eq
    rw [Nat.add_mod (3*a) 1,Nat.add_mod (3*b) 1,e3]
  · exact half a b eq

theorem orbitMod (t a b D : Nat) (eq : a%(2^t*D)=b%(2^t*D)) :
    orbit a t%D=orbit b t%D := by
  induction t generalizing a b with
  | zero => simpa [orbit] using eq
  | succ t ih =>
    change orbit (step a) t%D=orbit (step b) t%D
    apply ih
    rw [show 2^(t+1)*D=2*(2^t*D) by rw [Nat.pow_succ]; ac_rfl] at eq
    exact stepMod a b _ eq

theorem oddCount_le (a t : Nat) : oddCount a t≤t := by
  induction t generalizing a with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    have H := ih (step a)
    have E := Nat.mod_lt a (by decide : 0<2)
    unfold oddCount
    omega

def modulus : Nat := 2^155*3^134

theorem modulus_dvd (t e : Nat) (ht : t≤133) (he : e≤134) :
    2^t*(3^e*2^22) ∣ modulus := by
  refine ⟨2^(133-t)*3^(134-e),?_⟩
  unfold modulus
  have e2 : (2:Nat)^155=2^22*2^t*2^(133-t) := by
    rw [←Nat.pow_add,←Nat.pow_add,show 22+t+(133-t)=155 by omega]
  have e3 : (3:Nat)^134=3^e*3^(134-e) := by
    rw [←Nat.pow_add,show e+(134-e)=134 by omega]
  rw [e2,e3]
  ac_rfl

def clearPair (n u t s : Nat) : Bool :=
  let B := 3*seed u+2
  let D := 3^(oddCount B s+1)*2^22
  decide ((orbit (3*n+2) t*2^s)%D ≠ (orbit B s*2^s)%D)

def clearSeed (n u : Nat) : Bool :=
  (List.range 134).all (fun t => (List.range 134).all (fun s => clearPair n u t s))

theorem excludeCongruent (n n0 : Nat) (eq : n%modulus=n0%modulus)
    (ok : ∀ u<8, clearSeed n0 u=true) : ¬R370ReserveShiftedSeedActive.Cut n := by
  rintro ⟨p,h,v,E⟩
  have need := necessary n p v E h.2.2.2.2.2.2.2.1
  let B := 3*seed p.u+2
  let D := 3^(oddCount B p.sx+1)*2^22
  let x := orbit (3*n+2) p.tx
  let y := orbit B p.sx
  change y≤x ∧ (x-y)*2^p.sx%D=0 at need
  have ht : p.tx<134 := by have H := h.2.2.2.1; omega
  have hs : p.sx<134 := by have H := h.2.2.2.2.1; omega
  have beta := oddCount_le B p.sx
  have dv : 2^p.tx*D ∣ modulus := modulus_dvd _ _ (by omega) (by omega)
  have ex := scaleMod n n0 modulus 3 eq
  have ex' : (3*n+2)%modulus=(3*n0+2)%modulus := by
    rw [Nat.add_mod (3*n) 2,Nat.add_mod (3*n0) 2,ex]
  have tmp := congrArg (fun a : Nat => a%(2^p.tx*D)) ex'
  change ((3*n+2)%modulus)%(2^p.tx*D)=((3*n0+2)%modulus)%(2^p.tx*D) at tmp
  rw [Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dv] at tmp
  have xm : x%D=orbit (3*n0+2) p.tx%D := orbitMod _ _ _ _ tmp
  have same : (x*2^p.sx)%D=(y*2^p.sx)%D := by
    conv => lhs; lhs; lhs; rw [show x=(x-y)+y by omega]
    rw [Nat.add_mul,Nat.add_mod,need.2,Nat.zero_add,Nat.mod_mod]
  have yes := List.all_eq_true.mp (ok p.u h.1) p.tx (List.mem_range.mpr ht)
  have no := List.all_eq_true.mp yes p.sx (List.mem_range.mpr hs)
  have bad : (orbit (3*n0+2) p.tx*2^p.sx)%D ≠ (y*2^p.sx)%D :=
    of_decide_eq_true no
  apply bad
  have E := scaleMod x _ D (2^p.sx) xm
  rw [Nat.mul_comm (2^p.sx) x, Nat.mul_comm (2^p.sx) (orbit (3*n0+2) p.tx)] at E
  exact E.symm.trans same
private theorem A0 : clearSeed R370Y58Terminal62.A 0=true := by decide +kernel
private theorem A1 : clearSeed R370Y58Terminal62.A 1=true := by decide +kernel
private theorem A2 : clearSeed R370Y58Terminal62.A 2=true := by decide +kernel
private theorem A3 : clearSeed R370Y58Terminal62.A 3=true := by decide +kernel
private theorem A4 : clearSeed R370Y58Terminal62.A 4=true := by decide +kernel
private theorem A5 : clearSeed R370Y58Terminal62.A 5=true := by decide +kernel
private theorem A6 : clearSeed R370Y58Terminal62.A 6=true := by decide +kernel
private theorem A7 : clearSeed R370Y58Terminal62.A 7=true := by decide +kernel

theorem noCutA (x : Nat) (eq : x%modulus=R370Y58Terminal62.A%modulus) :
    ¬ R370ReserveShiftedSeedActive.Cut x := by
  apply excludeCongruent _ _ eq
  intro u hu
  have disj : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by omega
  rcases disj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact A0
  · exact A1
  · exact A2
  · exact A3
  · exact A4
  · exact A5
  · exact A6
  · exact A7
private theorem J0 : clearSeed R370Y58Terminal62.J 0=true := by decide +kernel
private theorem J1 : clearSeed R370Y58Terminal62.J 1=true := by decide +kernel
private theorem J2 : clearSeed R370Y58Terminal62.J 2=true := by decide +kernel
private theorem J3 : clearSeed R370Y58Terminal62.J 3=true := by decide +kernel
private theorem J4 : clearSeed R370Y58Terminal62.J 4=true := by decide +kernel
private theorem J5 : clearSeed R370Y58Terminal62.J 5=true := by decide +kernel
private theorem J6 : clearSeed R370Y58Terminal62.J 6=true := by decide +kernel
private theorem J7 : clearSeed R370Y58Terminal62.J 7=true := by decide +kernel

theorem noCutJ (x : Nat) (eq : x%modulus=R370Y58Terminal62.J%modulus) :
    ¬ R370ReserveShiftedSeedActive.Cut x := by
  apply excludeCongruent _ _ eq
  intro u hu
  have disj : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by omega
  rcases disj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact J0
  · exact J1
  · exact J2
  · exact J3
  · exact J4
  · exact J5
  · exact J6
  · exact J7

def apA (n : Nat) := R370Y58Height.a.at (4*(386+modulus*n))
def apJ (n : Nat) := R370Y58Height.j.at (4*(386+modulus*n))

theorem noCutAPA (n : Nat) : ¬R370ReserveShiftedSeedActive.Cut (apA n) := by
  apply noCutA
  have E : apA n=R370Y58Terminal62.A+modulus*(29548117155177824256*n) := by
    unfold apA R370Y58Height.a Phase85Unweighted.Prog.at R370Y58Terminal62.A
    simp only [Nat.mul_add]
    rw [show 7387029288794456064*(4*386)=11405573221898640162816 by decide, ←Nat.add_assoc,
      show 1131099875562376657917+11405573221898640162816=12536673097461016820733 by decide]
    congr 1
    calc
      7387029288794456064*(4*(modulus*n)) = modulus*((4*7387029288794456064)*n) := by ac_rfl
      _ = _ := by rw [show (4:Nat)*7387029288794456064=29548117155177824256 by decide]
  rw [E,Nat.add_mul_mod_self_left]

theorem noCutAPJ (n : Nat) : ¬R370ReserveShiftedSeedActive.Cut (apJ n) := by
  apply noCutJ
  have E : apJ n=R370Y58Terminal62.J+modulus*(3505953353861431296*n) := by
    unfold apJ R370Y58Height.j Phase85Unweighted.Prog.at R370Y58Terminal62.J
    simp only [Nat.mul_add]
    rw [show 876488338465357824*(4*386)=1353297994590512480256 by decide, ←Nat.add_assoc,
      show 134207651250809339781+1353297994590512480256=1487505645841321820037 by decide]
    congr 1
    calc
      876488338465357824*(4*(modulus*n)) = modulus*((4*876488338465357824)*n) := by ac_rfl
      _ = _ := by rw [show (4:Nat)*876488338465357824=3505953353861431296 by decide]
  rw [E,Nat.add_mul_mod_self_left]

end R370ReserveXVetoAP62
