import Mer515

namespace Mer519
open Mer273 (q q0)
open TerrasClock (orbit orbit_add oddCount)
open Mer399Renew (enter renewal)
open Mer272R (A B)
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted (Transfer)
open Height267 (Exact)
open P53Balance (NewDown weights522)

set_option maxHeartbeats 1500000

def Inner14 (g w : Nat) : Prop := ∃ b, w=1+2^(2*g+1)*b ∧ 3^g*b%64=14
def Guard14 (d g t : Nat) : Prop := ∃ z b, q t=1+2^(2*d)*z ∧
  3^d*z=1+2^(2*g+1)*b ∧ 3^g*b%64=14

private theorem odd3 (d : Nat) : 3^d%2=1 := by
  rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]
  decide

theorem innerDepth {g w : Nat} (a : Inner14 g w) : Exact (2*g+2) (w-1) := by
  obtain ⟨b,e,h⟩ := a
  have h4 : 3^g*b%4=2 := by omega
  have eq : Nat.ModEq 4 (3^g*b) (3^g*2) := by
    have r : 3^g%2=1 := odd3 g
    change 3^g*b%4=3^g*2%4
    omega
  have f := Nat.ModEq.cancel_left_of_coprime
    ((by decide : Nat.Coprime 4 3).pow_right g) eq
  have b4 : b%4=2 := f
  rw [Height267.exactMod,e,Nat.add_sub_cancel_left,
    show 2*g+2+1=2*g+1+2 by omega,Nat.pow_add 2 (2*g+1) 2,
    Nat.mul_mod_mul_left,show b%2^2=2 from b4,←Nat.pow_succ]


theorem innerPhase {g w : Nat} (hg : 1≤g) (a : Inner14 g w) : w%16=1 := by
  have v := innerDepth a
  rw [Height267.exactMod] at v
  obtain ⟨b,e,_⟩ := a
  have p : 0<w := by omega
  have dv : 16 ∣ 2^(2*g+2) := Nat.pow_dvd_pow 2 (by omega : 4≤2*g+2)
  have dv' : 16 ∣ 2^(2*g+2+1) := Nat.pow_dvd_pow 2 (by omega : 4≤2*g+2+1)
  have r := congrArg (fun x : Nat => x%16) v
  change (w-1)%2^(2*g+2+1)%16=2^(2*g+2)%16 at r
  rw [Nat.mod_mod_of_dvd _ dv',Nat.mod_eq_zero_of_dvd dv] at r
  omega

variable {d g t : Nat}

theorem depth (hg : 1≤g) (a : Guard14 d g t) : Exact (2*d) (q t-1) := by
  obtain ⟨z,b,e,h,m⟩ := a
  have u := innerPhase hg (show Inner14 g (3^d*z) from ⟨b,h,m⟩)
  have zo : z%2=1 := by
    have r : 3^d*z%2=1 := by omega
    rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at r
    exact r
  rw [Height267.exactMod,e,Nat.add_sub_cancel_left,Nat.pow_succ,Nat.mul_mod_mul_left,zo,Nat.mul_one]

theorem outsideOE (hg : 1≤g) (a : Guard14 d g t) : ¬ Mer399OE.Added (A t) := by
  rintro ⟨l,s,_,old,e⟩
  have ts := Mer272R.distinct e
  subst s
  have dl : d=l := by
    have := Height267.exactUnique (depth hg a) (Mer399OE.exactZ old)
    omega
  subst l
  obtain ⟨z,b,u,h,m⟩ := a
  obtain ⟨z',v,r⟩ := old
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    (Nat.add_left_cancel (u.symm.trans v))
  subst z'
  have := innerPhase hg (show Inner14 g (3^d*z) from ⟨b,h,m⟩)
  omega

theorem outsideRenew (hg : 1≤g) (a : Guard14 d g t) : ¬ Mer399Renew.Added (A t) := by
  rintro ⟨l,f,s,_,hf,old,e⟩
  have ts := Mer272R.distinct e
  subst s
  have dl : d=l := by
    have := Height267.exactUnique (depth hg a) (Mer399Renew.depth hf old)
    omega
  subst l
  obtain ⟨z,b,u,h,m⟩ := a
  obtain ⟨z',v,r⟩ := old
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    (Nat.add_left_cancel (u.symm.trans v))
  subst z'
  have gf : g=f := by
    have := Height267.exactUnique (innerDepth (show Inner14 g (3^d*z) from ⟨b,h,m⟩))
      (Mer399Renew.innerDepth r)
    omega
  subst f
  obtain ⟨b',h',m'⟩ := r
  have bb := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    (Nat.add_left_cancel (h.symm.trans h'))
  subst b'
  omega

theorem fresh (hd : 5≤d) (hg : 1≤g) (a : Guard14 d g t) :
    LiveNow (A t) ∧ ¬Mer399Renew.Updated (A t) := by
  have ph : q t%1024=1 := by
    obtain ⟨z,_,e,_⟩ := a
    have dv : 1024 ∣ 2^(2*d) := Nat.pow_dvd_pow 2 (by omega : 10≤2*d)
    rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv z)]
  obtain ⟨live,old⟩ := Mer508.previous ph
  exact ⟨live,fun h => h.elim (fun p => p.elim old (outsideOE hg a)) (outsideRenew hg a)⟩

theorem before5 (v : Nat) :
    orbit (1+(14+64*v)) 5=40+162*v ∧ orbit (2+3*(14+64*v)) 5=13+54*v := by
  rw [show 1+(14+64*v)=15+2^5*(2*v) by omega,
      show 2+3*(14+64*v)=44+2^5*(6*v) by omega,
      Power261.liftOrbit,Power261.liftOrbit,show orbit 15 5=40 by decide,
      show orbit 44 5=13 by decide,show oddCount 15 5=4 by decide,
      show oddCount 44 5=2 by decide]
  constructor <;> omega

theorem close6 (v : Nat) :
    orbit (1+(14+64*v)) 6=20+81*v ∧ orbit (2+3*(14+64*v)) 6=20+81*v := by
  rw [TerrasClock.orbit_succ _ 5,TerrasClock.orbit_succ _ 5,
      (before5 v).1,(before5 v).2]
  have p := TerrasClock.shortcut_even (show (40+162*v)%2=0 by omega)
  have r := TerrasClock.shortcut_odd (show (13+54*v)%2=1 by omega)
  constructor <;> omega

def steps (d g : Nat) := 2*d+1+2*g+6

theorem prefixBooks (hd : 5≤d) (a : Guard14 d g t) :
    ∃ v, ∀ n : Nat,
      orbit (q t) (2*d+1+2*g+n)=orbit (1+(14+64*v)) n ∧
      orbit (Mer273.Rest.F (q t)) (2*d+1+2*g+n)=orbit (2+3*(14+64*v)) n := by
  obtain ⟨z,b,e,h,m⟩ := a
  have eq := Nat.mod_add_div (3^g*b) 64
  rw [m] at eq
  refine ⟨3^g*b/64,?_⟩
  intro n
  obtain ⟨p,r,u,f⟩ := Mer399OE.seeds d hd
  have slope : 3^(oddCount 11 (2*d))*(9*z)=3*(3^d*z) := by
    calc
      _ = 3*(3^(oddCount 11 (2*d)+1)*z) := by rw [Nat.pow_succ]; ring
      _ = _ := by rw [f]
  rw [eq,show 2*d+1+2*g+n=2*d+(1+(2*g+n)) by omega,
    e,Mer273.Rest.Fshift,show Mer273.Rest.F 1=11 by decide,
    orbit_add _ (2*d),orbit_add _ (2*d),Power261.liftOrbit,Power261.liftOrbit,p,r,u,slope,
    h,show (2:Nat)^(2*g+1)=2*2^(2*g) from Nat.pow_succ',Nat.mul_assoc 2 (2^(2*g)) b,
    orbit_add _ 1,orbit_add _ 1,(enter _).1,(enter _).2,
    orbit_add _ (2*g),orbit_add _ (2*g),(renewal g b).1,(renewal g b).2]
  exact ⟨rfl,rfl⟩

theorem meet (hd : 5≤d) (a : Guard14 d g t) :
    orbit (q t) (steps d g)=orbit (Mer273.Rest.F (q t)) (steps d g) := by
  obtain ⟨v,h⟩ := prefixBooks hd a
  rw [steps,(h 6).1,(h 6).2,(close6 v).1,(close6 v).2]

theorem predecessor (hd : 5≤d) (a : Guard14 d g t) :
    orbit (q t) (steps d g-1)≠orbit (Mer273.Rest.F (q t)) (steps d g-1) := by
  obtain ⟨v,h⟩ := prefixBooks hd a
  rw [show steps d g-1=2*d+1+2*g+5 by unfold steps; omega,
    (h 5).1,(h 5).2,(before5 v).1,(before5 v).2]
  omega

theorem route (hd : 5≤d) (a : Guard14 d g t) :
    Transfer (B t) → Transfer (A t) := Mer273.Rest.pay (meet hd a)

theorem progression (hd : 5≤d) (g : Nat) :
    ∃ T < 2^(2*d+1+2*g+6), ∀ j : Nat, Guard14 d g (T+2^(2*d+1+2*g+6)*j) := by
  rw [show 2*d+1+2*g+6=2*d+(2*g+1+6) by omega]
  obtain ⟨b,_,hb⟩ := Mer515.power g 14 6
  obtain ⟨z,_,hz⟩ := Mer515.power d (1+2^(2*g+1)*b) (2*g+1+6)
  obtain ⟨T,lt,ht⟩ := Mer515.solve q0 292 (1+2^(2*d)*z) (2*d+(2*g+1+6))
  refine ⟨T,lt,?_⟩
  intro j
  have eq := ht (T+2^(2*d+(2*g+1+6))*j) (Nat.add_mul_mod_self_left _ _ _)
  obtain ⟨u,eu,mu⟩ := Mer514.split (k:=2*d) (l:=2*g+1+6)
    (Nat.one_lt_pow (by omega : 2*d≠0) (by decide : 1<(2:Nat))) eq
  have pos : 2*g+1≠0 := by omega
  obtain ⟨v,ev,mv⟩ := Mer514.split (k:=2*g+1) (l:=6)
    (Nat.one_lt_pow pos (by decide : 1<(2:Nat))) (hz u mu)
  have f := hb v mv
  exact ⟨u,v,eu,ev,f⟩

theorem oddClocks (s : Nat) (hs : 19≤s) (odd : s%2=1) :
    ∃ d≥5, s=steps d 1 ∧ ∃ T<2^s, ∀ j : Nat, Guard14 d 1 (T+2^s*j) := by
  let k := s/2-4
  have hk : 5≤k := by unfold k; omega
  have e : s=steps k 1 := by unfold steps k; omega
  refine ⟨k,hk,e,?_⟩
  rw [e]
  exact progression hk 1

end Mer519
