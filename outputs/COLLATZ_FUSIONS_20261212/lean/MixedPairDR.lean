import K2DoubleShadow46
namespace MixedPairDR
open CollatzCharacterBridge CoberturaV4Kernel TerrasClock Base0Variable620 Base0Early620 Base0Regional574

def R (x : Nat) := (27*x+22)/128

theorem rBooks {x : Nat} (g : x%128=94) :
    Path x 7 (9*R x+2) 5 454 "EOOOOEO" ∧ Path (9*x+2) 7 (R x) 1 16 "EEEEOEE" := by
  let u := x/128
  have e : x=94+128*u := by dsimp [u]; omega
  have h := liftPath (show Path 94 7 182 5 454 "EOOOOEO" by unfold Path; decide) u
  have k := liftPath (show Path 848 7 20 1 16 "EEEEOEE" by unfold Path; decide) (9*u)
  rw [e]; unfold R
  constructor
  · rw [show 9*((27*(94+128*u)+22)/128)+2=182+3^5*u by omega]; exact h
  · rw [show 9*(94+128*u)+2=848+2^7*(9*u) by omega,
        show (27*(94+128*u)+22)/128=20+3^1*(9*u) by omega]; exact k

theorem dLess {x : Nat} (h : x%64=14) : 0<D x ∧ D x<x := by unfold D; omega
theorem rLess {x : Nat} (h : x%128=94) : 0<R x ∧ R x<x := by unfold R; omega

inductive Route : Nat → Nat → Nat → Nat → Prop
  | stop (x) : Route x x 0 0
  | d {x y a b} : x%64=14 → Route (D x) y a b → Route x y (a+1) b
  | r {x y a b} : x%128=94 → Route (R x) y a b → Route x y a (b+1)

theorem lengthBound {x y a b} (p : Route x y a b) : y+a+b≤x := by
  induction p with
  | stop => omega
  | d g _ ih => have := dLess g; omega
  | r g _ ih => have := rLess g; omega

theorem terminates (x : Nat) : ∃ y a b, Route x y a b ∧ y%64≠14 ∧ y%128≠94 := by
  by_cases h : x%64=14
  · obtain ⟨y,a,b,p,e⟩ := terminates (D x)
    exact ⟨y,a+1,b,.d h p,e⟩
  · by_cases k : x%128=94
    · obtain ⟨y,a,b,p,e⟩ := terminates (R x)
      exact ⟨y,a,b+1,.r k p,e⟩
    · exact ⟨x,0,0,.stop x,h,k⟩
termination_by x
decreasing_by
  · exact (dLess h).2
  · exact (rLess k).2

def Meet (x n z : Nat) := orbit x n=z ∧ orbit (9*x+2) n=z
theorem transport {x y a b n z} (p : Route x y a b) (hit : Meet y n z) :
    Meet x (6*a+7*b+n) z := by
  induction p with
  | stop => simpa using hit
  | @d x y a b guard _ ih =>
    obtain ⟨l,r,_⟩ := renewal guard
    obtain ⟨f,g⟩ := ih hit
    unfold Meet
    rw [show 6*(a+1)+7*b+n=6+(6*a+7*b+n) by omega,orbit_add x 6,orbit_add (9*x+2) 6,l,r]
    exact ⟨g,f⟩
  | @r x y a b guard _ ih =>
    obtain ⟨l,r⟩ := rBooks guard
    obtain ⟨f,g⟩ := ih hit
    unfold Meet
    rw [show 6*a+7*(b+1)+n=7+(6*a+7*b+n) by omega,orbit_add x 7,orbit_add (9*x+2) 7,l.1,r.1]
    exact ⟨g,f⟩

inductive Exit : Nat → Nat → Nat → Prop
  | e46 (u : Nat) : Exit (46+64*u) 6 (20+27*u)
  | e30 (u : Nat) : Exit (30+128*u) 7 (20+81*u)
  | e59 (u : Nat) : Exit (59+128*u) 7 (38+81*u)
  | e118 (u : Nat) : Exit (118+256*u) 8 (38+81*u)
  | e190 (u : Nat) : Exit (190+256*u) 8 (182+243*u)
  | e219 (u : Nat) : Exit (219+256*u) 8 (209+243*u)
  | e66 (u : Nat) : Exit (66+512*u) 9 (11+81*u)
  | e126 (u : Nat) : Exit (126+512*u) 9 (182+729*u)
  | e363 (u : Nat) : Exit (363+512*u) 9 (173+243*u)
  | e411 (u : Nat) : Exit (411+512*u) 9 (587+729*u)
  | e438 (u : Nat) : Exit (438+512*u) 9 (209+243*u)
  | e439 (u : Nat) : Exit (439+512*u) 9 (209+243*u)

theorem consume {x y a b n z} (p : Route x y a b) (e : Exit y n z) :
    Meet x (6*a+7*b+n) z := by
  apply transport p
  cases e with
  | e46 u => exact ⟨(row46 u).1.1,(row46 u).2.1⟩
  | e30 u => exact ⟨(row30 u).1.1,(row30 u).2.1⟩
  | e59 u => exact ⟨(row59 u).1.1,(row59 u).2.1⟩
  | e118 u => exact ⟨(row118 u).1.1,(row118 u).2.1⟩
  | e190 u => exact ⟨(row190 u).1.1,(row190 u).2.1⟩
  | e219 u => exact ⟨(row219 u).1.1,(row219 u).2.1⟩
  | e66 u => exact ⟨(row66 u).1.1,(row66 u).2.1⟩
  | e126 u => exact ⟨(row126 u).1.1,(row126 u).2.1⟩
  | e363 u => exact ⟨(row363 u).1.1,(row363 u).2.1⟩
  | e411 u => exact ⟨(row411 u).1.1,(row411 u).2.1⟩
  | e438 u => exact ⟨(row438 u).1.1,(row438 u).2.1⟩
  | e439 u => exact ⟨(row439 u).1.1,(row439 u).2.1⟩

theorem base0 (t h d y nd nr n z : Nat) (phase : t%1024=620) (hh : 10≤h)
    (entry : B t+1=2^h*d) (odd : d%2=1)
    (p : Route (J (G h d)) y nd nr) (e : Exit y n z) (pa : Transfer (a t)) : Transfer (w t) := by
  have m := consume p e
  exact Base0Early620.edge t h d 0 _ phase hh entry odd (by simp) (m.1.trans m.2.symm) pa

theorem base0IH (t h d y nd nr n z : Nat) (phase : t%1024=620) (hh : 10≤h)
    (entry : B t+1=2^h*d) (odd : d%2=1)
    (p : Route (J (G h d)) y nd nr) (e : Exit y n z) (ih : IH (w t)) : Transfer (w t) :=
  base0 t h d y nd nr n z phase hh entry odd p e (ih _ (by unfold a w; omega))

theorem normalize (v : Nat) (og : v%2=1) :
    orbit (v-1) 2=J v ∧ orbit (9*v-1) 2=9*J v+2 := by
  let q := v/4
  by_cases g : v%4=1
  · have eq : v=1+4*q := by dsimp [q]; omega
    unfold J
    simp only [if_pos g]
    rw [eq]
    constructor
    · rw [show (1+4*q)-1=0+2^2*(1*q) by omega,(CoberturaInverted.cylinder _ _ _).1]
      change 0+1*(1*q)=_; omega
    · rw [show 9*(1+4*q)-1=8+2^2*(9*q) by omega,(CoberturaInverted.cylinder _ _ _).1]
      change 2+1*(9*q)=_; omega
  · have eq : v=3+4*q := by dsimp [q]; omega
    unfold J
    simp only [if_neg g]
    rw [eq]
    constructor
    · rw [show (3+4*q)-1=2+2^2*(1*q) by omega,(CoberturaInverted.cylinder _ _ _).1]

      change 2+3*(1*q)=_; omega
    · rw [show 9*(3+4*q)-1=26+2^2*(9*q) by omega,(CoberturaInverted.cylinder _ _ _).1]
      change 20+3*(9*q)=_; omega

open K2DoubleShadow46 in
theorem k2Cut (u r q : Nat) (hr : 6≤r) (he : x u+1=2^r*q) (odd : q%2=1) :
    orbit (m u) (r+10)=9*J (g r q)+2 ∧ orbit (y u) (r+26)=J (g r q) := by
  obtain ⟨a,b⟩ := runs u r q hr he
  have og : g r q%2=1 := by simp [g,Nat.mul_mod,Nat.pow_mod 3,odd]
  obtain ⟨l,k⟩ := normalize _ og
  constructor
  · rw [show r+10=(8+r)+2 by omega,orbit_add,orbit_add,(prefixM u).1,
        show orbit (x u) r=9*g r q-1 by omega,k]
  · rw [show r+26=(24+r)+2 by omega,orbit_add,orbit_add,(prefixY u).1,
        show orbit (27*x u-5) r=g r q-1 by omega,l]

open K2DoubleShadow46 in
theorem k2 (u r q v nd nr n z : Nat) (hr : 6≤r) (he : x u+1=2^r*q) (odd : q%2=1)
    (p : Route (J (g r q)) v nd nr) (e : Exit v n z) (hm : C (m u)) : C (y u) := by
  obtain ⟨l,k⟩ := k2Cut u r q hr he odd
  obtain ⟨f,g'⟩ := consume p e
  have c := (CoberturaInverted.converges_shift _ (r+10)).mpr hm
  rw [l] at c
  have cz := (CoberturaInverted.converges_shift _ (6*nd+7*nr+n)).mpr c
  rw [g',← f] at cz
  have cy := (CoberturaInverted.converges_shift _ _).mp cz
  rw [← k] at cy
  exact (CoberturaInverted.converges_shift _ _).mp cy

open K2DoubleShadow46 in
theorem sampleDR : t 2072822836659=132660661546205 ∧ x 2072822836659+1=2^18*82712017054375673 ∧ 82712017054375673%2=1 ∧
    (J (g 18 82712017054375673))%64=14 ∧ D (J (g 18 82712017054375673))%128=94 ∧ (R (D (J (g 18 82712017054375673))))%512=66 ∧
    orbit (m 2072822836659) 50=4177150125159482055587 ∧ orbit (y 2072822836659) 66=4177150125159482055587 := by decide +kernel

open K2DoubleShadow46 in
theorem sampleRD : t 866976689587=55486508133597 ∧ x 866976689587+1=2^18*34595040862474259 ∧ 34595040862474259%2=1 ∧
    (J (g 18 34595040862474259))%128=94 ∧ R (J (g 18 34595040862474259))%64=14 ∧ (D (R (J (g 18 34595040862474259))))%512=66 ∧
    orbit (m 866976689587) 50=5241391193745656903117 ∧ orbit (y 866976689587) 66=5241391193745656903117 := by decide +kernel
end MixedPairDR
