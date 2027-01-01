import K2Mer310

namespace Mer399OE
open Mer273 (I J high q q0)
open Mer272R (A B)
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (X Y Transfer)
open TerrasClock (orbit orbit_add oddCount oddCount_add)
open Height267 (root rootSpec Exact)
open P53Balance (NewDown weights522)

set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

-- A linear congruence with odd slope.  Its root is canonical, also for x > b.
def solve (b c x k : Nat) := root (b+(2^k-x)) c k

theorem solveSpec (b c x k : Nat) (lt : x<2^k) (odd : c%2=1)
    (co : Nat.Coprime (2^k) c) :
    solve b c x k < 2^k ∧ ∀ t, (b+c*t)%2^k=x ↔ t%2^k=solve b c x k := by
  obtain ⟨lo,dv⟩ := rootSpec (b+(2^k-x)) c odd k
  change 2^k ∣ b+(2^k-x)+c*solve b c x k at dv
  rw [Nat.add_right_comm] at dv
  have dv' : 2^k ∣ x+(2^k-x) := by rw [Nat.add_sub_of_le lt.le]
  have eq := Nat.ModEq.add_right_cancel' (2^k-x)
    (dv.modEq_zero_nat.trans dv'.modEq_zero_nat.symm)
  have spec : (b+c*solve b c x k)%2^k=x :=
    Eq.trans eq (Nat.mod_eq_of_lt lt)
  refine ⟨lo, fun t => ?_⟩
  constructor
  · intro h
    have e : Nat.ModEq (2^k) (b+c*t) (b+c*solve b c x k) := h.trans spec.symm
    have f := Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' b e)
    exact Eq.trans f (Nat.mod_eq_of_lt lo)
  · intro h
    have e : Nat.ModEq (2^k) t (solve b c x k) := h.trans (Nat.mod_eq_of_lt lo).symm
    exact Eq.trans ((e.mul_left c).add_left b) spec

private theorem odd3 (d : Nat) : 3^d%2=1 := by
  rw [Nat.pow_mod,show 3%2=1 by decide,one_pow]
  decide

def z0 (d : Nat) := solve 0 (3^d) 5 5
def seed (d : Nat) := 1+2^(2*d)*z0 d
def width (d : Nat) := 2*d+5
def residue (d : Nat) := solve q0 (3^292) (seed d) (width d)
def line (d n : Nat) := residue d + 2^(width d)*n
def Guard (d t : Nat) := ∃ z, q t=1+2^(2*d)*z ∧ 3^d*z%32=5

theorem zSpec (d : Nat) : z0 d < 32 ∧ ∀ z, 3^d*z%32=5 ↔ z%32=z0 d := by
  have h := solveSpec 0 (3^d) 5 5 (by decide) (odd3 d)
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
  simp only [Nat.zero_add] at h
  exact h

private theorem ltPow {d : Nat} (hd : 5≤d) : 1<2^(2*d) :=
  Nat.one_lt_pow (by omega : 2*d≠0) (by decide : 1<(2:Nat))

private theorem bound {d : Nat} (hd : 5≤d) : seed d < 2^(width d) := by
  have u := Nat.mul_le_mul_left (2^(2*d)) (show z0 d+1≤32 from (zSpec d).1)
  rw [Nat.mul_add,Nat.mul_one] at u
  unfold seed width
  rw [Nat.pow_add]
  exact lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left (ltPow hd) _) u

theorem crt {d : Nat} (hd : 5≤d) (t : Nat) :
    Guard d t ↔ t%2^(width d)=residue d := by
  have h := solveSpec q0 (3^292) (seed d) (width d) (bound hd) (odd3 _)
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
  change Guard d t ↔ t%2^(width d)=solve q0 (3^292) (seed d) (width d)
  rw [←h.2 t]
  change Guard d t ↔ q t%2^(width d)=seed d
  constructor
  · rintro ⟨z,e,hz⟩
    have l := Nat.mod_add_div z 32
    rw [(zSpec d).2 z |>.mp hz] at l
    rw [e,←l,Nat.mul_add,←Nat.add_assoc]
    change (seed d+2^(2*d)*(32*(z/32)))%2^(width d)=_
    rw [←Nat.mul_assoc,show 2^(2*d)*32=2^(width d) from (Nat.pow_add 2 (2*d) 5).symm,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound hd)]
  · intro eq
    let u := q t / 2^(width d)
    have E : seed d+2^(width d)*u=q t := by rw [←eq]; exact Nat.mod_add_div _ _
    refine ⟨z0 d+32*u,?_,((zSpec d).2 _).mpr ?_⟩
    · rw [←E,seed,width,Nat.pow_add,Nat.mul_add (2^(2*d)) (z0 d),Nat.add_assoc,
        Nat.mul_assoc (2^(2*d)) (2^5) u]
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (zSpec d).1]

theorem lineSpec {d : Nat} (hd : 5≤d) (n : Nat) : Guard d (line d n) := by
  have h := solveSpec q0 (3^292) (seed d) (width d) (bound hd) (odd3 _)
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _)
  rw [crt hd,line,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show residue d < 2^(width d) from h.1)]

theorem exactZ {d t : Nat} (g : Guard d t) : Exact (2*d) (q t-1) := by
  obtain ⟨z,e,h⟩ := g
  have zo : z%2=1 := by
    have r : 3^d*z%2=1 := by omega
    rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at r
    exact r
  rw [Height267.exactMod,e,Nat.add_sub_cancel_left,Nat.pow_succ,Nat.mul_mod_mul_left,
    zo,Nat.mul_one]

theorem disjoint {d e t : Nat} (a : Guard d t) (b : Guard e t) : d=e :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (Height267.exactUnique (exactZ a) (exactZ b))

-- Each further OE from the two unit seeds increments both odd counts by one.
theorem seeds (d : Nat) (hd : 5≤d) :
    orbit 1 (2*d)=1 ∧ orbit 11 (2*d)=1 ∧
    oddCount 1 (2*d)=d ∧ oddCount 11 (2*d)+1=d := by
  induction d,hd using Nat.le_induction with
  | base => decide +kernel
  | succ d _ ih =>
    obtain ⟨p,r,l,m⟩ := ih
    rw [Nat.mul_succ,orbit_add,orbit_add 11,oddCount_add,oddCount_add 11,p,r,l,
      show orbit 1 2=1 by decide,show oddCount 1 2=1 by decide,m]
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem close5 (v : Nat) :
    orbit (1+(5+32*v)) 5=2+9*v ∧ orbit (1+3*(5+32*v)) 5=2+9*v := by
  rw [show 1+(5+32*v)=6+2^5*v by omega,
      show 1+3*(5+32*v)=16+2^5*(3*v) by omega,
      Power261.liftOrbit,Power261.liftOrbit,show orbit 6 5=2 by decide,
      show orbit 16 5=2 by decide,show oddCount 6 5=2 by decide,show oddCount 16 5=1 by decide]
  constructor <;> omega

theorem meet {d t : Nat} (hd : 5≤d) (g : Guard d t) :
    orbit (q t) (2*d+5)=orbit (Mer273.Rest.F (q t)) (2*d+5) := by
  obtain ⟨z,e,h⟩ := g
  obtain ⟨p,r,l,m⟩ := seeds d hd
  have slope : 3^(oddCount 11 (2*d))*(9*z)=3*(3^d*z) := by
    calc
      _ = 3*(3^(oddCount 11 (2*d)+1)*z) := by rw [Nat.pow_succ]; ring
      _ = _ := by rw [m]
  have v := Nat.mod_add_div (3^d*z) 32
  rw [h] at v
  have stop := close5 (3^d*z/32)
  rw [e,Mer273.Rest.Fshift,show Mer273.Rest.F 1=11 by decide,
    orbit_add _ (2*d),orbit_add _ (2*d),Power261.liftOrbit,Power261.liftOrbit,p,r,l,slope]
  rw [v] at stop
  exact stop.1.trans stop.2.symm

theorem books {d t : Nat} (hd : 5≤d) (g : Guard d t) :
    orbit (X (A t)) (399+(2*d+5))=orbit (X (B t)) (849+(2*d+5)) ∧
    orbit (Y (B t)) 450=Y (A t) := by
  refine ⟨?_,Mer273.yContact _⟩
  rw [A,B,orbit_add _ 399,orbit_add _ 849,(Mer273.highHit t).1,(Mer273.highHit t).2]
  exact meet hd g

theorem route {d t : Nat} (hd : 5≤d) (g : Guard d t) :
    Transfer (B t) → Transfer (A t) := Mer273.Rest.pay (meet hd g)

theorem first : residue 5=31938 := by decide +kernel

theorem qClass {d t : Nat} (hd : 5≤d) (g : Guard d t) : q t%1024=1 := by
  obtain ⟨z,e,_⟩ := g
  have dv : 1024 ∣ 2^(2*d) := Nat.pow_dvd_pow 2 (by omega : 10≤2*d)
  rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv z)]

theorem phase {d t : Nat} (hd : 5≤d) (g : Guard d t) : t%1024=194 := by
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

theorem height {d t : Nat} (hd : 5≤d) (g : Guard d t) : Exact 399 (9*A t+7) := by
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

abbrev Prior := K2Mer310.Updated
def Added (x : Nat) : Prop := ∃ d t : Nat, 5≤d ∧ Guard d t ∧ x=A t
def Updated (x : Nat) : Prop := Prior x ∨ Added x
def Remaining := Rest Updated

theorem fresh {d t : Nat} (hd : 5≤d) (g : Guard d t) : LiveNow (A t) ∧ ¬Prior (A t) := by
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

theorem retained (t : Nat) : LiveNow (B t) ∧ ¬Updated (B t) := by
  have b := K2Mer310.retained (high t)
  refine ⟨b.1,?_⟩
  rintro (old|⟨_,u,_,_,e⟩)
  · exact b.2 old
  · exact Mer271.cross81 (high t) (high u) e

theorem price (t : Nat) : NewDown (A t) (B t) ∧
    AutoRank.wt weights522 (A t)=1 ∧ AutoRank.wt weights522 (B t)=1 :=
  K2Mer300.price t

theorem pay (rem : Remaining) {d t : Nat} (hd : 5≤d) (g : Guard d t) : Transfer (A t) :=
  route hd g (rem _ (retained t).1 (retained t).2)

theorem restore (rem : Remaining) : K2Mer310.Remaining := by
  intro x live off
  by_cases h : Added x
  · obtain ⟨_,_,hd,g,rfl⟩ := h
    exact pay rem hd g
  · exact rem x live (fun e => e.elim off h)

theorem remaining_iff : K2Mer310.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)),restore⟩

theorem exact_delta (x : Nat) : (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Added x := by
  constructor
  · exact fun ⟨_,h,u⟩ => u.resolve_left h
  · rintro ⟨d,t,hd,g,rfl⟩
    exact ⟨(fresh hd g).1,(fresh hd g).2,.inr ⟨d,t,hd,g,rfl⟩⟩

theorem gain {d : Nat} (hd : 5≤d) (n : Nat) :
    LiveNow (A (line d n)) ∧ ¬Prior (A (line d n)) ∧ Updated (A (line d n)) :=
  (exact_delta _).mpr ⟨d,_,hd,lineSpec hd n,rfl⟩

theorem unique {d e n m : Nat} (hd : 5≤d) (he : 5≤e)
    (eq : A (line d n)=A (line e m)) : d=e ∧ n=m := by
  have u := Mer272R.distinct eq
  have h := lineSpec hd n
  rw [u] at h
  have de := disjoint h (lineSpec he m)
  subst e
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) (Nat.add_left_cancel u)⟩
end Mer399OE
