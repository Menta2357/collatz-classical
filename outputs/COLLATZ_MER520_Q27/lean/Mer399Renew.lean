import Mer399OE

namespace Mer399Renew
open Mer273 (I J high q q0)
open Mer272R (A B)
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (X Y Transfer)
open TerrasClock (orbit orbit_add oddCount)
open Height267 (Exact)
open P53Balance (NewDown weights522)
open Mer399OE (solve solveSpec)

set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

-- The two nested cylinders use the same odd-slope linear congruence.
def Inner (g w : Nat) : Prop := ∃ b, w=1+2^(2*g+1)*b ∧ 3^g*b%16=2
def Guard (d g t : Nat) : Prop := ∃ z, q t=1+2^(2*d)*z ∧ Inner g (3^d*z)
def b0 (g : Nat) := solve 0 (3^g) 2 4
def w0 (g : Nat) := 1+2^(2*g+1)*b0 g
def bits (g : Nat) := (2*g+1)+4
def z0 (d g : Nat) := solve 0 (3^d) (w0 g) (bits g)
def seed (d g : Nat) := 1+2^(2*d)*z0 d g
def width (d g : Nat) := 2*d+bits g
def residue (d g : Nat) := solve q0 (3^292) (seed d g) (width d g)
def line (d g n : Nat) := residue d g + 2^(width d g)*n

private theorem odd3 (d : Nat) : 3^d%2=1 := by
  rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]
  decide

private theorem powerSpec (d x k : Nat) (lt : x<2^k) :
    solve 0 (3^d) x k < 2^k ∧ ∀ z, (3^d*z)%2^k=x ↔ z%2^k=solve 0 (3^d) x k := by
  have h := solveSpec 0 (3^d) x k lt (odd3 d)
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
  simp only [Nat.zero_add] at h
  exact h

private theorem bound {k l y : Nat} (hk : k≠0) (hy : y<2^l) :
    1+2^k*y<2^(k+l) := by
  have u := Nat.mul_le_mul_left (2^k) (show y+1≤2^l from hy)
  rw [Nat.mul_add,Nat.mul_one] at u
  rw [Nat.pow_add,Nat.add_comm 1]
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.one_lt_pow hk (by decide : 1<(2:Nat))) _) u

private theorem layer {k l y : Nat} {P : Nat → Prop} (hk : k≠0)
    (hy : y<2^l) (spec : ∀ z, P z ↔ z%2^l=y) (x : Nat) :
    (∃ z, x=1+2^k*z ∧ P z) ↔ x%2^(k+l)=1+2^k*y := by
  constructor
  · rintro ⟨z,e,hz⟩
    have a := Nat.mod_add_div z (2^l)
    rw [(spec z).mp hz] at a
    rw [e,←a,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,←Nat.pow_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound hk hy)]
  · intro eq
    let u := x/2^(k+l)
    have E : 1+2^k*y+2^(k+l)*u=x := by rw [←eq]; exact Nat.mod_add_div _ _
    refine ⟨y+2^l*u,?_,(spec _).mpr ?_⟩
    · rw [←E,Nat.pow_add,Nat.mul_add (2^k) y,Nat.add_assoc,Nat.mul_assoc (2^k) (2^l) u]
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]

theorem innerSpec (g w : Nat) : Inner g w ↔ w%2^(bits g)=w0 g :=
  layer (k:=2*g+1) (l:=4) (y:=b0 g) (P:=fun b => 3^g*b%16=2)
    (Nat.succ_ne_zero _) (powerSpec g 2 4 (by decide)).1 (powerSpec g 2 4 (by decide)).2 w

theorem zSpec (d g : Nat) : z0 d g < 2^(bits g) ∧
    ∀ z, Inner g (3^d*z) ↔ z%2^(bits g)=z0 d g := by
  have lo : w0 g<2^(bits g) :=
    bound (k:=2*g+1) (l:=4) (y:=b0 g) (Nat.succ_ne_zero _) (powerSpec g 2 4 (by decide)).1
  have h := powerSpec d _ _ lo
  exact ⟨h.1,fun z => (innerSpec g _).trans (h.2 z)⟩

theorem crt {d : Nat} (hd : 5≤d) (g : Nat) :
    residue d g < 2^(width d g) ∧ ∀ t, Guard d g t ↔ t%2^(width d g)=residue d g := by
  have k : 2*d≠0 := by omega
  have lo : seed d g < 2^(width d g) := bound k (zSpec d g).1
  have h := solveSpec q0 (3^292) _ _ lo (odd3 _)
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
  exact ⟨h.1,fun t => (layer k (zSpec d g).1 (zSpec d g).2 (q t)).trans (h.2 t)⟩

theorem lineSpec {d : Nat} (hd : 5≤d) (g n : Nat) : Guard d g (line d g n) := by
  rw [(crt hd g).2,line,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (crt hd g).1]

theorem first : residue 5 1=101570 := by decide +kernel

theorem innerPhase {g w : Nat} (hg : 1≤g) (a : Inner g w) : w%8=1 := by
  obtain ⟨b,e,_⟩ := a
  have dv : 8 ∣ 2^(2*g+1) := Nat.pow_dvd_pow 2 (by omega : 3≤2*g+1)
  rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv b)]

theorem innerDepth {g w : Nat} (a : Inner g w) : Exact (2*g+2) (w-1) := by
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

theorem depth {d g t : Nat} (hg : 1≤g) (a : Guard d g t) : Exact (2*d) (q t-1) := by
  obtain ⟨z,e,h⟩ := a
  have u := innerPhase hg h
  have zo : z%2=1 := by
    have r : 3^d*z%2=1 := by omega
    rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at r
    exact r
  rw [Height267.exactMod,e,Nat.add_sub_cancel_left,Nat.pow_succ,Nat.mul_mod_mul_left,zo,Nat.mul_one]

theorem disjoint {d g e f t : Nat} (hg : 1≤g) (hf : 1≤f)
    (x : Guard d g t) (y : Guard e f t) : d=e ∧ g=f := by
  have de := Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    (Height267.exactUnique (depth hg x) (depth hf y))
  subst e
  obtain ⟨z,u,h⟩ := x
  obtain ⟨z',v,l⟩ := y
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    (Nat.add_left_cancel (u.symm.trans v))
  subst z'
  have r := Height267.exactUnique (innerDepth h) (innerDepth l)
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (Nat.add_right_cancel r)⟩

-- Both arms keep their orientation. The parameter x is local to D(x).
theorem block (r : Nat) :
    orbit (1+4*r) 2=1+3*r ∧ orbit (2+3*(4*r)) 2=2+3*(3*r) := by
  rw [show 1+4*r=1+2^2*r by rfl,show 2+3*(4*r)=2+2^2*(3*r) by omega,
    Power261.liftOrbit,Power261.liftOrbit,show orbit 1 2=1 by decide,
    show orbit 2 2=2 by decide,show oddCount 1 2=1 by decide,show oddCount 2 2=1 by decide]
  exact ⟨rfl,rfl⟩

theorem strict (r : Nat) (p : 0<r) : 3*r<4*r := by omega

theorem renewal (g b : Nat) :
    orbit (1+2^(2*g)*b) (2*g)=1+3^g*b ∧
    orbit (2+3*(2^(2*g)*b)) (2*g)=2+3*(3^g*b) := by
  induction g generalizing b with
  | zero => simp [orbit]
  | succ g ih =>
    have u : 2^(2*(g+1))*b=4*(2^(2*g)*b) := by
      rw [Nat.mul_succ,Nat.pow_add]; ring
    rw [u,show 2*(g+1)=2+2*g by omega,orbit_add _ 2,orbit_add _ 2,
      (block _).1,(block _).2, Nat.mul_left_comm 3 (2^(2*g)) b,
      Nat.pow_succ 3 g,Nat.mul_assoc (3^g) 3 b]
    exact ih (3*b)

theorem enter (x : Nat) :
    orbit (1+(1+2*x)) 1=1+x ∧ orbit (1+3*(1+2*x)) 1=2+3*x := by
  rw [show 1+(1+2*x)=2+2^1*x by omega,show 1+3*(1+2*x)=4+2^1*(3*x) by omega,
    Power261.liftOrbit,Power261.liftOrbit,show orbit 2 1=1 by decide,
    show orbit 4 1=2 by decide,show oddCount 2 1=0 by decide,show oddCount 4 1=0 by decide]
  simp

theorem close4 (v : Nat) :
    orbit (1+(2+16*v)) 4=2+9*v ∧ orbit (2+3*(2+16*v)) 4=2+9*v := by
  rw [show 1+(2+16*v)=3+2^4*v by omega,show 2+3*(2+16*v)=8+2^4*(3*v) by omega,
    Power261.liftOrbit,Power261.liftOrbit,show orbit 3 4=2 by decide,
    show orbit 8 4=2 by decide,show oddCount 3 4=2 by decide,show oddCount 8 4=1 by decide]
  constructor <;> omega

theorem center {g w : Nat} (a : Inner g w) :
    orbit (1+w) (2*g+5)=orbit (1+3*w) (2*g+5) := by
  obtain ⟨b,e,h⟩ := a
  have v := Nat.mod_add_div (3^g*b) 16
  rw [h] at v
  have st := close4 (3^g*b/16)
  rw [v] at st
  rw [e,show (2:Nat)^(2*g+1)=2*2^(2*g) from Nat.pow_succ',Nat.mul_assoc 2 (2^(2*g)) b,
    show 2*g+5=1+(2*g+4) by omega,orbit_add _ 1,orbit_add _ 1,(enter _).1,(enter _).2,
    orbit_add _ (2*g),orbit_add _ (2*g),(renewal g b).1,(renewal g b).2]
  exact st.1.trans st.2.symm

def steps (d g : Nat) := 2*d+(2*g+5)

theorem meet {d g t : Nat} (hd : 5≤d) (a : Guard d g t) :
    orbit (q t) (steps d g)=orbit (Mer273.Rest.F (q t)) (steps d g) := by
  obtain ⟨z,e,h⟩ := a
  obtain ⟨p,r,l,m⟩ := Mer399OE.seeds d hd
  have slope : 3^(oddCount 11 (2*d))*(9*z)=3*(3^d*z) := by
    calc
      _ = 3*(3^(oddCount 11 (2*d)+1)*z) := by rw [Nat.pow_succ]; ring
      _ = _ := by rw [m]
  rw [steps,e,Mer273.Rest.Fshift,show Mer273.Rest.F 1=11 by decide,
    orbit_add _ (2*d),orbit_add _ (2*d),Power261.liftOrbit,Power261.liftOrbit,p,r,l,slope]
  exact center h

theorem books {d g t : Nat} (hd : 5≤d) (a : Guard d g t) :
    orbit (X (A t)) (399+steps d g)=orbit (X (B t)) (849+steps d g) ∧
    orbit (Y (B t)) 450=Y (A t) := by
  refine ⟨?_,Mer273.yContact _⟩
  rw [A,B,orbit_add _ 399,orbit_add _ 849,(Mer273.highHit t).1,(Mer273.highHit t).2]
  exact meet hd a

theorem route {d g t : Nat} (hd : 5≤d) (a : Guard d g t) :
    Transfer (B t) → Transfer (A t) := Mer273.Rest.pay (meet hd a)

-- Transport the historical screen using only q mod 1024, without assuming the previous guard.
theorem qClass {d j t : Nat} (hd : 5≤d) (g : Guard d j t) : q t%1024=1 := by
  obtain ⟨z,e,_⟩ := g
  have dv : 1024 ∣ 2^(2*d) := Nat.pow_dvd_pow 2 (by omega : 10≤2*d)
  rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv z)]

theorem phase {d j t : Nat} (hd : 5≤d) (g : Guard d j t) : t%1024=194 := by
  have e : Nat.ModEq 1024 (q0+3^292*t) (q0+3^292*194) :=
    (qClass hd g).trans (by decide +kernel : (1:Nat)=(q0+3^292*194)%1024)
  have f := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime 1024 (3^292))
    (Nat.ModEq.add_left_cancel' q0 e)
  exact f

private theorem parity (u : Nat) (p : u%1024=1) :
    u%2=1 ∧ ∀ m, orbit (Mer273.Rest.F u) 1 ≠ 2^m := by
  refine ⟨by omega,?_⟩
  have H := TerrasClock.shortcut_odd (by omega : (9*u+2)%2=1)
  intro m
  change TerrasClock.shortcut (9*u+2) ≠ 2^m
  cases m with
  | zero => omega
  | succ m => rw [Nat.pow_succ]; omega

theorem height {d j t : Nat} (hd : 5≤d) (g : Guard d j t) : Exact 399 (9*A t+7) := by
  rw [A,Height267.exactMod,Mer273.highBook,Nat.pow_succ 2 399,Nat.mul_mod_mul_left,
    (parity _ (qClass hd g)).1,Nat.mul_one]

private theorem avoidWin (t : Nat) (ph : t%1024=194) (r s : Nat)
    (lt : r<64) (ne : r≠31) (e : t=Mer273.Rest.win r s) : False := by
  have f := (Mer273.Rest.success lt ne s).1
  rw [←e] at f
  have r2 : r=2 := by clear e; omega
  rw [r2] at e
  have g : Mer273.Rest.win 2 s =
      Mer273.Rest.start 5697 14 + 2^14*s := rfl
  rw [e,g] at ph
  have k : Mer273.Rest.start 5697 14%1024≠194 := by decide +kernel
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 1024 ∣ 2^14) s),Nat.add_zero,Nat.mod_mod] at ph
  exact k ph

private theorem avoid291 (t : Nat) (ph : t%1024=194) (m : Mer288.Selected t) : False := by
  have ok : Mer288.codes.all (fun r => decide (r%1024≠194))=true := by decide +kernel
  have n : (t%4096)%1024≠194 := of_decide_eq_true (List.all_eq_true.mp ok (t%4096) m)
  clear m ok
  omega

private theorem avoid310 (p : Mer307.Row) (n : Nat) :
    (Mer307.t0 p+2^(Mer307.D p+11)*n)%64≠2 := by
  have dv : 64 ∣ 2^(Mer307.D p+11) := Nat.pow_dvd_pow 2 (by omega : 6≤Mer307.D p+11)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv n),Nat.add_zero,Nat.mod_mod]
  cases p <;> decide +kernel

theorem previous {d j t : Nat} (hd : 5≤d) (g : Guard d j t) : LiveNow (A t) ∧ ¬K2Mer310.Updated (A t) := by
  have ph := phase hd g
  have p : t%64=2 := by clear g; omega
  have f := (Mer273.Rest.fresh (t:=t) (e:=0) (by rw [p]; decide)
    (height hd g) (parity _ (qClass hd g)).2).1
  refine ⟨f.1,?_⟩
  rintro (((((old|ad285)|ad291)|ad300)|ad304)|ad310)
  · exact f.2 old
  · rcases ad285 with ⟨u,h,e⟩ | ⟨r,s,lt,ne,e⟩
    · have eq : t=u := Mer272R.distinct e
      have h' := Mer272R.phase h
      clear f e h g
      omega
    · exact avoidWin t ph r s lt ne (Mer272R.distinct e)
  · obtain ⟨u,sel,e⟩ := ad291
    have eq : t=u := Mer272R.distinct e
    subst u
    exact avoid291 t ph sel
  · obtain ⟨u,h,_,e⟩ := ad300
    have eq : t=u := Mer272R.distinct e
    clear f e g
    omega
  · obtain ⟨n,e⟩ := ad304
    rw [K2Mer304.form] at e
    have eq : t=392651391+2^29*n := Mer272R.distinct e
    clear f e g
    omega
  · obtain ⟨r,n,e⟩ := ad310
    rw [K2Mer310.form] at e
    have eq : t=Mer307.t0 r+2^(Mer307.D r+11)*n := Mer272R.distinct e
    rw [eq] at p
    exact avoid310 r n p

abbrev Prior := Mer399OE.Updated
def Added (x : Nat) : Prop := ∃ d g t : Nat, 5≤d ∧ 1≤g ∧ Guard d g t ∧ x=A t
def Updated (x : Nat) : Prop := Prior x ∨ Added x
def Remaining := Rest Updated

private theorem incompatible (w : Nat) (p : w%8=1) (r : w%32=5) : False := by omega

theorem outsideParent {d g t : Nat} (hg : 1≤g) (a : Guard d g t) :
    ¬Mer399OE.Added (A t) := by
  rintro ⟨k,s,_,old,e⟩
  have ts := Mer272R.distinct e
  subst s
  have dk := Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    (Height267.exactUnique (depth hg a) (Mer399OE.exactZ old))
  subst k
  obtain ⟨z,u,h⟩ := a
  obtain ⟨z',v,l⟩ := old
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2))
    (Nat.add_left_cancel (u.symm.trans v))
  subst z'
  exact incompatible _ (innerPhase hg h) l

theorem fresh {d g t : Nat} (hd : 5≤d) (hg : 1≤g) (a : Guard d g t) :
    LiveNow (A t) ∧ ¬Prior (A t) :=
  ⟨(previous hd a).1,fun u => u.elim (previous hd a).2 (outsideParent hg a)⟩

theorem retained (t : Nat) : LiveNow (B t) ∧ ¬Updated (B t) := by
  have b := Mer399OE.retained t
  refine ⟨b.1,?_⟩
  rintro (old|⟨_,_,u,_,_,_,e⟩)
  · exact b.2 old
  · exact Mer271.cross81 (high t) (high u) e

theorem price (t : Nat) : NewDown (A t) (B t) ∧
    AutoRank.wt weights522 (A t)=1 ∧ AutoRank.wt weights522 (B t)=1 :=
  Mer399OE.price t

theorem pay (rem : Remaining) {d g t : Nat} (hd : 5≤d) (a : Guard d g t) : Transfer (A t) :=
  route hd a (rem _ (retained t).1 (retained t).2)

theorem restore (rem : Remaining) : Mer399OE.Remaining := by
  intro x live off
  by_cases h : Added x
  · obtain ⟨_,_,_,hd,_,g,rfl⟩ := h
    exact pay rem hd g
  · exact rem x live (fun e => e.elim off h)

theorem remaining_iff : Mer399OE.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)),restore⟩

theorem exact_delta (x : Nat) : (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Added x := by
  constructor
  · exact fun ⟨_,h,u⟩ => u.resolve_left h
  · rintro ⟨d,g,t,hd,hg,a,rfl⟩
    exact ⟨(fresh hd hg a).1,(fresh hd hg a).2,.inr ⟨d,g,t,hd,hg,a,rfl⟩⟩

theorem gain {d g : Nat} (hd : 5≤d) (hg : 1≤g) (n : Nat) :
    LiveNow (A (line d g n)) ∧ ¬Prior (A (line d g n)) ∧ Updated (A (line d g n)) :=
  (exact_delta _).mpr ⟨d,g,_,hd,hg,lineSpec hd g n,rfl⟩

theorem unique {d g e f n m : Nat} (hd : 5≤d) (hg : 1≤g) (he : 5≤e) (hf : 1≤f)
    (eq : A (line d g n)=A (line e f m)) : d=e ∧ g=f ∧ n=m := by
  have u := Mer272R.distinct eq
  have h := lineSpec hd g n
  rw [u] at h
  obtain ⟨de,gf⟩ := disjoint hg hf h (lineSpec he f m)
  subst e
  subst f
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) (Nat.add_left_cancel u)⟩

end Mer399Renew
