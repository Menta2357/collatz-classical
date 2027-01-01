import Base0Variable620
namespace Base0Early620
open CollatzCharacterBridge CoberturaV4Kernel TerrasClock Base0Regional574 Base0Variable620
def J (g : Nat) := if g%4=1 then (g-1)/4 else (3*g-1)/4
def D (x : Nat) := (9*x+2)/64
def turns : Nat → Nat → Nat
  | 0,x => x
  | r+1,x => turns r (D x)

theorem row46 (u : Nat) : Path (46+64*u) 6 (20+27*u) 3 38 "EOOOEE" ∧
    Path (9*(46+64*u)+2) 6 (20+27*u) 1 32 "EEEEEO" := by
  constructor
  · have p : Path 46 6 20 3 38 "EOOOEE" := by unfold Path; decide +kernel
    rw [show (46+64*u)=46+2^6*(1*u) by omega,show 20+27*u=20+3^3*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 416 6 20 1 32 "EEEEEO" := by unfold Path; decide +kernel
    rw [show (9*(46+64*u)+2)=416+2^6*(9*u) by omega,show 20+27*u=20+3^1*(9*u) by omega]
    exact liftPath p (9*u)

theorem row30 (u : Nat) : Path (30+128*u) 7 (20+81*u) 4 130 "EOOOOEE" ∧
    Path (9*(30+128*u)+2) 7 (20+81*u) 2 112 "EEEEOEO" := by
  constructor
  · have p : Path 30 7 20 4 130 "EOOOOEE" := by unfold Path; decide +kernel
    rw [show (30+128*u)=30+2^7*(1*u) by omega,show 20+81*u=20+3^4*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 272 7 20 2 112 "EEEEOEO" := by unfold Path; decide +kernel
    rw [show (9*(30+128*u)+2)=272+2^7*(9*u) by omega,show 20+81*u=20+3^2*(9*u) by omega]
    exact liftPath p (9*u)

theorem row59 (u : Nat) : Path (59+128*u) 7 (38+81*u) 4 85 "OOEOOEE" ∧
    Path (9*(59+128*u)+2) 7 (38+81*u) 2 67 "OEEEEEO" := by
  constructor
  · have p : Path 59 7 38 4 85 "OOEOOEE" := by unfold Path; decide +kernel
    rw [show (59+128*u)=59+2^7*(1*u) by omega,show 38+81*u=38+3^4*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 533 7 38 2 67 "OEEEEEO" := by unfold Path; decide +kernel
    rw [show (9*(59+128*u)+2)=533+2^7*(9*u) by omega,show 38+81*u=38+3^2*(9*u) by omega]
    exact liftPath p (9*u)

theorem row118 (u : Nat) : Path (118+256*u) 8 (38+81*u) 4 170 "EOOEOOEE" ∧
    Path (9*(118+256*u)+2) 8 (38+81*u) 2 152 "EEEOEEEO" := by
  constructor
  · have p : Path 118 8 38 4 170 "EOOEOOEE" := by unfold Path; decide +kernel
    rw [show (118+256*u)=118+2^8*(1*u) by omega,show 38+81*u=38+3^4*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 1064 8 38 2 152 "EEEOEEEO" := by unfold Path; decide +kernel
    rw [show (9*(118+256*u)+2)=1064+2^8*(9*u) by omega,show 38+81*u=38+3^2*(9*u) by omega]
    exact liftPath p (9*u)

theorem row190 (u : Nat) : Path (190+256*u) 8 (182+243*u) 5 422 "EOOOOOEE" ∧
    Path (9*(190+256*u)+2) 8 (182+243*u) 3 368 "EEEEOOEO" := by
  constructor
  · have p : Path 190 8 182 5 422 "EOOOOOEE" := by unfold Path; decide +kernel
    rw [show (190+256*u)=190+2^8*(1*u) by omega,show 182+243*u=182+3^5*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 1712 8 182 3 368 "EEEEOOEO" := by unfold Path; decide +kernel
    rw [show (9*(190+256*u)+2)=1712+2^8*(9*u) by omega,show 182+243*u=182+3^3*(9*u) by omega]
    exact liftPath p (9*u)

theorem row219 (u : Nat) : Path (219+256*u) 8 (209+243*u) 5 287 "OOEOOOEE" ∧
    Path (9*(219+256*u)+2) 8 (209+243*u) 3 233 "OEEEEOEO" := by
  constructor
  · have p : Path 219 8 209 5 287 "OOEOOOEE" := by unfold Path; decide +kernel
    rw [show (219+256*u)=219+2^8*(1*u) by omega,show 209+243*u=209+3^5*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 1973 8 209 3 233 "OEEEEOEO" := by unfold Path; decide +kernel
    rw [show (9*(219+256*u)+2)=1973+2^8*(9*u) by omega,show 209+243*u=209+3^3*(9*u) by omega]
    exact liftPath p (9*u)

theorem row66 (u : Nat) : Path (66+512*u) 9 (11+81*u) 4 286 "EOEOEOOEE" ∧
    Path (9*(66+512*u)+2) 9 (11+81*u) 2 268 "EEOEEEEEO" := by
  constructor
  · have p : Path 66 9 11 4 286 "EOEOEOOEE" := by unfold Path; decide +kernel
    rw [show (66+512*u)=66+2^9*(1*u) by omega,show 11+81*u=11+3^4*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 596 9 11 2 268 "EEOEEEEEO" := by unfold Path; decide +kernel
    rw [show (9*(66+512*u)+2)=596+2^9*(9*u) by omega,show 11+81*u=11+3^2*(9*u) by omega]
    exact liftPath p (9*u)

theorem row126 (u : Nat) : Path (126+512*u) 9 (182+729*u) 6 1330 "EOOOOOOEE" ∧
    Path (9*(126+512*u)+2) 9 (182+729*u) 4 1168 "EEEEOOOEO" := by
  constructor
  · have p : Path 126 9 182 6 1330 "EOOOOOOEE" := by unfold Path; decide +kernel
    rw [show (126+512*u)=126+2^9*(1*u) by omega,show 182+729*u=182+3^6*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 1136 9 182 4 1168 "EEEEOOOEO" := by unfold Path; decide +kernel
    rw [show (9*(126+512*u)+2)=1136+2^9*(9*u) by omega,show 182+729*u=182+3^4*(9*u) by omega]
    exact liftPath p (9*u)

theorem row363 (u : Nat) : Path (363+512*u) 9 (173+243*u) 5 367 "OOEOEOOEE" ∧
    Path (9*(363+512*u)+2) 9 (173+243*u) 3 313 "OEEEOEEEO" := by
  constructor
  · have p : Path 363 9 173 5 367 "OOEOEOOEE" := by unfold Path; decide +kernel
    rw [show (363+512*u)=363+2^9*(1*u) by omega,show 173+243*u=173+3^5*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 3269 9 173 3 313 "OEEEOEEEO" := by unfold Path; decide +kernel
    rw [show (9*(363+512*u)+2)=3269+2^9*(9*u) by omega,show 173+243*u=173+3^3*(9*u) by omega]
    exact liftPath p (9*u)

theorem row411 (u : Nat) : Path (411+512*u) 9 (587+729*u) 6 925 "OOEOOOOEE" ∧
    Path (9*(411+512*u)+2) 9 (587+729*u) 4 763 "OEEEEOOEO" := by
  constructor
  · have p : Path 411 9 587 6 925 "OOEOOOOEE" := by unfold Path; decide +kernel
    rw [show (411+512*u)=411+2^9*(1*u) by omega,show 587+729*u=587+3^6*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 3701 9 587 4 763 "OEEEEOOEO" := by unfold Path; decide +kernel
    rw [show (9*(411+512*u)+2)=3701+2^9*(9*u) by omega,show 587+729*u=587+3^4*(9*u) by omega]
    exact liftPath p (9*u)

theorem row438 (u : Nat) : Path (438+512*u) 9 (209+243*u) 5 574 "EOOEOOOEE" ∧
    Path (9*(438+512*u)+2) 9 (209+243*u) 3 520 "EEEOEEOEO" := by
  constructor
  · have p : Path 438 9 209 5 574 "EOOEOOOEE" := by unfold Path; decide +kernel
    rw [show (438+512*u)=438+2^9*(1*u) by omega,show 209+243*u=209+3^5*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 3944 9 209 3 520 "EEEOEEOEO" := by unfold Path; decide +kernel
    rw [show (9*(438+512*u)+2)=3944+2^9*(9*u) by omega,show 209+243*u=209+3^3*(9*u) by omega]
    exact liftPath p (9*u)

theorem row439 (u : Nat) : Path (439+512*u) 9 (209+243*u) 5 331 "OOOEEOOEE" ∧
    Path (9*(439+512*u)+2) 9 (209+243*u) 3 277 "OEOEEEEEO" := by
  constructor
  · have p : Path 439 9 209 5 331 "OOOEEOOEE" := by unfold Path; decide +kernel
    rw [show (439+512*u)=439+2^9*(1*u) by omega,show 209+243*u=209+3^5*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 3953 9 209 3 277 "OEOEEEEEO" := by unfold Path; decide +kernel
    rw [show (9*(439+512*u)+2)=3953+2^9*(9*u) by omega,show 209+243*u=209+3^3*(9*u) by omega]
    exact liftPath p (9*u)

theorem row14 (u : Nat) : Path (14+64*u) 6 (20+81*u) 4 146 "EOOOEO" ∧
    Path (9*(14+64*u)+2) 6 (2+9*u) 0 0 "EEEEEE" := by
  constructor
  · have p : Path 14 6 20 4 146 "EOOOEO" := by unfold Path; decide +kernel
    rw [show (14+64*u)=14+2^6*(1*u) by omega,show 20+81*u=20+3^4*(1*u) by omega]
    exact liftPath p (1*u)
  · have p : Path 128 6 2 0 0 "EEEEEE" := by unfold Path; decide +kernel
    rw [show (9*(14+64*u)+2)=128+2^6*(9*u) by omega,show 2+9*u=2+3^0*(9*u) by omega]
    exact liftPath p (9*u)

theorem cut (t h d : Nat) (hh : 10≤h) (entry : B t+1=2^h*d) (odd : d%2=1) :
    orbit (X (w t)) (h+15)=J (G h d) ∧ orbit (X (a t)) (h+2)=9*J (G h d)+2 := by
  let k := h-6
  have hk : h=k+6 := by dsimp [k]; omega
  let z := 2^k*d
  have ez : B t+1=64*z := by rw [entry,hk,Nat.pow_add]; dsimp [z]; change 2^k*64*d=64*(2^k*d); ac_rfl
  have za : B t=63+64*(z-1) := by omega
  have sh := (six (z-1)).1
  rw [← za] at sh
  have input : orbit (27*B t+5) 6+1=2^k*(81*d) := by
    rw [show 2^k*(81*d)=81*z by dsimp [z]; ac_rfl]; omega
  have br := (run input).1
  have ar := (run entry).1
  have eg : G h d=3^k*(81*d) := by
    unfold G; rw [show h-2=k+4 by omega,Nat.pow_add,Nat.mul_assoc]
  have nine : 3^h*d=9*G h d := by
    rw [eg,hk,Nat.pow_add]; change 3^k*729*d=9*(3^k*(81*d))
    rw [show 729=9*81 by decide]; ac_rfl
  have og : G h d%2=1 := by simp [G,Nat.mul_mod,Nat.pow_mod 3,odd]
  have xa : X (a t)=B t := by unfold X CoberturaInverted.X a B; omega
  have first : orbit (X (w t)) (h+13)=G h d-1 := by
    rw [show h+13=(13+6)+k by omega,orbit_add,orbit_add,(px t).1]; omega
  have second : orbit (X (a t)) h=9*G h d-1 := by rw [xa]; omega
  rw [show h+15=(h+13)+2 by omega,orbit_add,first,orbit_add,second]
  let q := G h d/4
  by_cases g : G h d%4=1
  · have eq : G h d=1+4*q := by dsimp [q]; omega
    unfold J
    simp only [if_pos g]
    rw [eq]
    constructor
    · rw [show (1+4*q)-1=0+2^2*(1*q) by omega,(CoberturaInverted.cylinder _ _ _).1]
      change 0+1*(1*q)=_; omega
    · rw [show 9*(1+4*q)-1=8+2^2*(9*q) by omega,(CoberturaInverted.cylinder _ _ _).1]
      change 2+1*(9*q)=_; omega
  · have eq : G h d=3+4*q := by dsimp [q]; omega
    unfold J
    simp only [if_neg g]
    rw [eq]
    constructor
    · rw [show (3+4*q)-1=2+2^2*(1*q) by omega,(CoberturaInverted.cylinder _ _ _).1]
      change 2+3*(1*q)=_; omega
    · rw [show 9*(3+4*q)-1=26+2^2*(9*q) by omega,(CoberturaInverted.cylinder _ _ _).1]
      change 20+3*(9*q)=_; omega

theorem cutWords (g : Nat) (odd : g%2=1) :
    Base0Second620.word (g-1) 2=(if g%4=1 then "EE" else "EO") ∧
    Base0Second620.word (9*g-1) 2=(if g%4=1 then "EE" else "EO") := by
  let q := g/4
  by_cases e : g%4=1
  · simp only [if_pos e]
    have eq : g=1+4*q := by dsimp [q]; omega
    rw [eq]; constructor
    · rw [show (1+4*q)-1=0+2^2*(1*q) by omega,Base0Second620.wordCylinder]; rfl
    · rw [show 9*(1+4*q)-1=8+2^2*(9*q) by omega,Base0Second620.wordCylinder]; rfl
  · simp only [if_neg e]
    have eq : g=3+4*q := by dsimp [q]; omega
    rw [eq]; constructor
    · rw [show (3+4*q)-1=2+2^2*(1*q) by omega,Base0Second620.wordCylinder]; rfl
    · rw [show 9*(3+4*q)-1=26+2^2*(9*q) by omega,Base0Second620.wordCylinder]; rfl

theorem renewal {x : Nat} (guard : x%64=14) :
    orbit x 6=9*D x+2 ∧ orbit (9*x+2) 6=D x ∧
    64*(55*D x-2)=9*(55*x-2) := by
  let u := x/64
  have e : x=14+64*u := by dsimp [u]; omega
  obtain ⟨l,r⟩ := row14 u
  rw [e,l.1,r.1]; unfold D; omega

theorem unwind (r x n : Nat) (pos : 0<x) (div : 64^r ∣ 55*x-2)
    (meet : orbit (turns r x) n=orbit (9*turns r x+2) n) :
    orbit x (6*r+n)=orbit (9*x+2) (6*r+n) := by
  induction r generalizing x with
  | zero => simpa [turns] using meet
  | succ r ih =>
    obtain ⟨q,hq⟩ := div
    rw [Nat.pow_succ,Nat.mul_right_comm] at hq
    have g : x%64=14 := by omega
    obtain ⟨l,k,id⟩ := renewal g
    have dpos : 0<D x := by unfold D; omega
    have dvd : 64^r ∣ 55*D x-2 := by
      refine ⟨9*q,?_⟩
      rw [show 64^r*(9*q)=9*(64^r*q) by ac_rfl]; omega
    have ret := ih (D x) dpos dvd meet
    rw [show 6*(r+1)+n=6+(6*r+n) by omega,orbit_add x 6,orbit_add (9*x+2) 6,l,k]
    exact ret.symm

theorem edge (t h d r n : Nat) (_phase : t%1024=620) (hh : 10≤h)
    (entry : B t+1=2^h*d) (odd : d%2=1)
    (div : 64^r ∣ 55*J (G h d)-2)
    (meet : orbit (turns r (J (G h d))) n=orbit (9*turns r (J (G h d))+2) n)
    (pa : Transfer (a t)) : Transfer (w t) := by
  obtain ⟨l,k⟩ := cut t h d hh entry odd
  have big : 8≤G h d := by
    have e : h-2=(h-4)+2 := by omega
    unfold G; rw [e,Nat.pow_add]
    have pos := Nat.pow_pos (by decide : 0<3) (n:=h-4)
    have dp : 0<d := by omega
    have p := Nat.mul_pos pos dp
    rw [show 3^(h-4)*3^2*d=9*(3^(h-4)*d) by change 3^(h-4)*9*d=_; ac_rfl]; omega
  have jp : 0<J (G h d) := by unfold J; split <;> omega
  have m := unwind r _ n jp div meet
  intro hx
  have c := (CoberturaInverted.converges_shift _ (h+15)).mpr hx
  rw [l] at c
  have e := (CoberturaInverted.converges_shift _ (6*r+n)).mpr c
  rw [m] at e
  have f := (CoberturaInverted.converges_shift _ (6*r+n)).mp e
  rw [← k] at f
  have y := pa ((CoberturaInverted.converges_shift _ (h+2)).mp f)
  apply (CoberturaInverted.converges_shift _ 13).mp
  rw [(py t).1]; exact y

theorem underIH (t h d r n : Nat) (phase : t%1024=620) (hh : 10≤h)
    (entry : B t+1=2^h*d) (odd : d%2=1) (div : 64^r ∣ 55*J (G h d)-2)
    (meet : orbit (turns r (J (G h d))) n=orbit (9*turns r (J (G h d))+2) n)
    (ih : IH (w t)) : Transfer (w t) :=
  edge t h d r n phase hh entry odd div meet (ih _ (by unfold a w; omega))
theorem sample1 :
    2689620160022764140%1024=620 ∧ B 2689620160022764140+1=2^40*5349829089 ∧ 5349829089%2=1 ∧
    64^2 ∣ 55*J (G 40 5349829089)-2 ∧ turns 2 (J (G 40 5349829089))%512=66 ∧
    orbit (X (w 2689620160022764140)) 76=5652332802596558682275456 ∧ orbit (X (a 2689620160022764140)) 63=5652332802596558682275456 := by decide +kernel

theorem sample2 :
    4936773437569030764%1024=620 ∧ B 4936773437569030764+1=2^40*9819562827 ∧ 9819562827%2=1 ∧
    64^2 ∣ 55*J (G 40 9819562827)-2 ∧ turns 2 (J (G 40 9819562827))%512=66 ∧
    orbit (X (w 4936773437569030764)) 76=31124416958477846831975402 ∧ orbit (X (a 4936773437569030764)) 63=31124416958477846831975402 := by decide +kernel
end Base0Early620
