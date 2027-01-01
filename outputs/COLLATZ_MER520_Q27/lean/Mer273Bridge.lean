import Height267

namespace Mer273
open Height267 (B Exact)
open Power263 (ap x)
open TerrasClock (orbit orbit_add oddCount shortcut shortcut_even shortcut_odd)
open CollatzCharacterBridge.CoberturaInverted (X Y Converges converges_shift Transfer)
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
set_option maxRecDepth 20000

def I (r : Nat) := Pivot259.i (ap r)
def J (r : Nat) := Pivot259.j (ap r)
def R : Nat := 785674868934070602178965760890138908716242040440311680196569025813
def c : Nat := 364425702259841855387293650155457179440661658838115235179325115669
def line (u : Nat) := c+2^218*u
def low (t : Nat) := c+2^219*t
def high (t : Nat) := R+2^219*t
def L : Nat := (B+3^292*c)/2^218
def lam (u : Nat) := L+3^292*u
def q0 : Nat := (L+3^292)/2
def q (t : Nat) := q0+3^292*t
def a (t : Nat) := (q0-2)/3+3^291*t

theorem book (u : Nat) : 9*I (line u)+7=2^398*lam u := by
  have E : B+3^292*c=2^218*L := by decide +kernel
  unfold I line lam
  rw [Height267.book,Nat.mul_add (3^292),←Nat.add_assoc,E,
      Nat.mul_left_comm (3^292) (2^218),←Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add]

theorem domain (r : Nat) : 2^398 ∣ 9*I r+7 ↔ ∃ u, r=line u := by
  constructor
  · intro dv
    change 2^(180+218) ∣ 9*Pivot259.i (ap r)+7 at dv
    rw [Height267.book,Nat.pow_add] at dv
    have d := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<2)) dv
    have b : 2^218 ∣ B+3^292*c := by decide +kernel
    have eq := d.modEq_zero_nat.trans b.modEq_zero_nat.symm
    have co : Nat.Coprime (2^218) (3^292) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have H := Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' B eq)
    have h : r%2^218=c := (show r%2^218=c%2^218 from H).trans (by decide +kernel)
    exact ⟨r/2^218,by unfold line; rw [←h,Nat.mod_add_div]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨lam u,book u⟩

private theorem xFrom (i b : Nat) (E : 9*i+7=2^398*b) : orbit (X i) 398=b := by
  have even : (9*i+7)%2=0 := by
    rw [E,show (2:Nat)^398=2*2^397 by decide +kernel,Nat.mul_assoc,Nat.mul_mod_right]
  have ho : X i%2=1 := by clear E; unfold X; omega
  have f : orbit (X i) 1=2^397*b := by
    change shortcut (X i)=_
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [shortcut_odd ho,←Nat.mul_assoc,←Nat.pow_succ',←E]
    clear E
    unfold X
    omega
  rw [show 398=1+397 by decide,orbit_add,f]
  exact (MCMinimum.pad b 397).1

theorem trace : orbit (x+3^184*c) 218=3*L+1 ∧ oddCount (x+3^184*c) 218=109 := by
  decide +kernel

theorem bridge (u : Nat) :
    orbit (X (I (line u))) 398=lam u ∧ orbit (X (J (line u))) 848=3*lam u+1 := by
  refine ⟨xFrom _ _ (book u),?_⟩
  have e : x+3^184*line u=x+3^184*c+2^218*(3^184*u) := by
    unfold line
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^184) (2^218)]
  unfold J
  rw [show 848=286+(344+218) by decide,orbit_add,Pivot259.xHit,orbit_add,
    Power263.prefix344,e,Power261.liftOrbit,trace.1,trace.2,←Nat.mul_assoc (3^109),
    show (3:Nat)^109*3^184=3*3^292 by decide +kernel]
  unfold lam
  rw [Nat.mul_add 3 L,←Nat.mul_assoc 3 (3^292),Nat.add_right_comm (3*L) 1]

theorem unified (r : Nat) (d : 2^398 ∣ 9*I r+7) :
    orbit (X (I r)) 398=(9*I r+7)/2^398 ∧
    orbit (X (J r)) 848=3*((9*I r+7)/2^398)+1 := by
  obtain ⟨u,rfl⟩ := (domain r).mp d
  rw [book,Nat.mul_div_cancel_left _ (by decide : 0<2^398)]
  exact bridge u

theorem lowLine (t : Nat) : low t=line (2*t) := by
  unfold low line
  rw [←Nat.mul_assoc,←Nat.pow_succ]

theorem highLine (t : Nat) : high t=line (1+2*t) := by
  unfold high line
  rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,←Nat.mul_assoc,←Nat.pow_succ,
    show c+2^218=R by decide +kernel]

theorem splitLine (u : Nat) : line u=low (u/2) ∨ line u=high (u/2) := by
  rw [lowLine,highLine]
  rcases Nat.mod_two_eq_zero_or_one u with e|e
  · exact Or.inl (congrArg line (show u=2*(u/2) by omega))
  · exact Or.inr (congrArg line (show u=1+2*(u/2) by omega))

theorem lowOdd (t : Nat) : lam (2*t)%2=1 := by
  unfold lam
  rw [Nat.mul_left_comm,Nat.add_mul_mod_self_left]
  decide +kernel

theorem lowHeight (t : Nat) : Exact 398 (9*I (low t)+7) := by
  rw [Height267.exactMod,lowLine,book,Nat.pow_succ 2 398,Nat.mul_mod_mul_left,lowOdd,Nat.mul_one]

theorem lowHit (t : Nat) :
    orbit (X (I (low t))) 399=orbit (X (J (low t))) 849 := by
  rw [lowLine,show 399=398+1 by decide,show 849=848+1 by decide,
    TerrasClock.orbit_succ _ 398,TerrasClock.orbit_succ _ 848,(bridge _).1,(bridge _).2]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  have h := lowOdd t
  rw [shortcut_odd h,shortcut_even (by omega : (3*lam (2*t)+1)%2=0)]

theorem highLam (t : Nat) : lam (1+2*t)=2*q t := by
  unfold lam q
  rw [Nat.mul_add (3^292),Nat.mul_one,←Nat.add_assoc,
      show L+3^292=2*q0 by decide +kernel,Nat.mul_left_comm (3^292) 2,←Nat.mul_add]

theorem highBook (t : Nat) : 9*I (high t)+7=2^399*q t := by
  rw [highLine,book,highLam,←Nat.mul_assoc,←Nat.pow_succ]

theorem highHit (t : Nat) :
    orbit (X (I (high t))) 399=q t ∧ orbit (X (J (high t))) 849=9*q t+2 := by
  rw [highLine,show 399=398+1 by decide,show 849=848+1 by decide,
    TerrasClock.orbit_succ _ 398,TerrasClock.orbit_succ _ 848,(bridge _).1,(bridge _).2,highLam]
  constructor
  · exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) (shortcut_even (by omega))
  · have h : (3*(2*q t)+1)%2=1 := by omega
    have H := shortcut_odd h
    omega

theorem qForm (t : Nat) : q t=3*a t+2 := by
  unfold q a
  rw [Nat.mul_add 3,←Nat.mul_assoc 3 (3^291),Nat.add_right_comm _ _ 2,
    show 3*((q0-2)/3)+2=q0 by decide +kernel,show (3:Nat)*3^291=3^292 by decide +kernel]

theorem viaA (t : Nat) :
    orbit (X (I (high t))) 399=X (a t) ∧ orbit (X (J (high t))) 849=Y (a t) := by
  rw [(highHit t).1,(highHit t).2,qForm]
  unfold X Y
  constructor <;> omega

theorem aPhase (t : Nat) : a t%81=48 ∧ (a t%2048=1137 ↔ t%2048=1494) := by
  unfold a
  constructor
  · rw [Nat.add_mod,Nat.mul_mod,show (3:Nat)^291%81=0 by decide +kernel,
      Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
    decide +kernel
  · have co : Nat.Coprime 2048 (3^291) := by decide +kernel
    have ee : ((q0-2)/3+3^291*1494)%2048=1137 := by decide +kernel
    constructor
    · intro h
      have m : Nat.ModEq 2048 ((q0-2)/3+3^291*t) ((q0-2)/3+3^291*1494) := h.trans ee.symm
      exact Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' _ m)
    · intro h
      rw [Nat.add_mod,Nat.mul_mod,h]
      decide +kernel

theorem six (u : Nat) :
    orbit (46+64*u) 6=20+27*u ∧ orbit (9*(46+64*u)+2) 6=20+27*u := by
  have E : 9*(46+64*u)+2=416+2^6*(9*u) := by omega
  rw [E,show 64=2^6 by decide,Power261.liftOrbit,Power261.liftOrbit,
      show orbit 46 6=20 by decide,show oddCount 46 6=3 by decide,
      show orbit 416 6=20 by decide,show oddCount 416 6=1 by decide]
  constructor <;> omega

theorem shortcutPhase (t : Nat) (phase : t%64=31) : q t%64=46 := by
  unfold q
  rw [Nat.add_mod,Nat.mul_mod,phase]
  decide +kernel

theorem exact400 (t : Nat) (phase : t%64=31) : Exact 400 (9*I (high t)+7) := by
  have h := shortcutPhase t phase
  have m : q t%4=2 := by omega
  rw [Height267.exactMod,highBook,show (2:Nat)^(400+1)=2^399*4 by decide +kernel,
      Nat.mul_mod_mul_left,m]
  decide +kernel

theorem shortcutHit (t : Nat) (phase : t%64=31) :
    orbit (X (I (high t))) 405=orbit (X (J (high t))) 855 := by
  have e := Nat.mod_add_div (q t) 64
  rw [shortcutPhase t phase] at e
  rw [show 405=399+6 by decide,show 855=849+6 by decide,orbit_add,orbit_add,
    (highHit t).1,(highHit t).2,←e]
  exact (six _).1.trans (six _).2.symm

theorem yContact (r : Nat) : orbit (Y (J r)) 450=Y (I r) := Pivot259.yHit (ap r)

private theorem follow (r : Nat) (source : Transfer (J r)) (cx : Converges (X (J r))) :
    Converges (Y (I r)) := by
  have y := (converges_shift (Y (J r)) 450).mpr (source cx)
  rw [yContact] at y
  exact y

private theorem fromHit (r s k : Nat) (hit : orbit (X (I r)) s=orbit (X (J r)) k)
    (source : Transfer (J r)) : Transfer (I r) := by
  intro h
  have h' := (converges_shift (X (I r)) s).mpr h
  rw [hit] at h'
  exact follow r source ((converges_shift (X (J r)) k).mp h')

theorem route398 (t : Nat) : Transfer (J (low t)) → Transfer (I (low t)) :=
  fromHit _ _ _ (lowHit t)

theorem route400 (t : Nat) (phase : t%64=31) :
    Transfer (J (high t)) → Transfer (I (high t)) :=
  fromHit _ _ _ (shortcutHit t phase)

theorem routeHigh (t : Nat) (aux : Transfer (a t)) (source : Transfer (J (high t))) :
    Transfer (I (high t)) := by
  intro hx
  have u := (converges_shift (X (I (high t))) 399).mpr hx
  rw [(viaA t).1] at u
  have v := aux u
  change Converges (Y (a t)) at v
  rw [←(viaA t).2] at v
  exact follow _ source ((converges_shift _ 849).mp v)

/-- Clase suficiente en el parámetro del corte común. -/
theorem oneSource (u : Nat) (guard : u%2=0 ∨ u%128=63) :
    Transfer (J (line u)) → Transfer (I (line u)) := by
  rcases guard with h|h
  · have e : line u=low (u/2) := by rw [lowLine,show 2*(u/2)=u by omega]
    rw [e]
    exact route398 _
  · have e : line u=high (u/2) := by rw [highLine,show 1+2*(u/2)=u by omega]
    rw [e]
    exact route400 _ (by omega)

theorem countGuard :
    ((List.range 128).filter (fun u => decide (u%2=0 ∨ u%128=63))).length=65 := by
  decide +kernel

end Mer273

