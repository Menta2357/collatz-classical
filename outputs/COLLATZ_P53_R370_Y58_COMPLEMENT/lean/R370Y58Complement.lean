import R370Y58HeightActive
import Base0K1L15

namespace R370Y58Complement
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock R370Y58Height

def Terminal (z : Nat) : Prop :=
  z=14 ∨ z=18 ∨ z=22 ∨ z=34 ∨ z=50 ∨ z=54

def Guard (h r z : Nat) : Prop :=
  ∃ b : Nat, center r = 4^h*b ∧ (3^h*b)%64 = z

private theorem pow129 (h : Nat) : (129^h)%64 = 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem inverseThree (h a : Nat) (ha : a < 64) : (3^h * (a * 43^h))%64 = a := by
  rw [show 3^h * (a * 43^h) = a * 129^h by
    rw [show (129:Nat) = 3*43 by decide, Nat.mul_pow]
    ac_rfl]
  rw [Nat.mul_mod, pow129 h, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt ha]

private theorem scale (h : Nat) : 64 * 4^h = 2^(2*h+6) := by
  rw [show (4:Nat) = 2^2 by decide, ← Nat.pow_mul, Nat.pow_add]
  rw [show (64:Nat) = 2^6 by decide, Nat.mul_comm]

private theorem goodOfResidue (h r a : Nat) (ha : a < 64)
    (same : center r % (4^h*64) = (4^h*(a*43^h)) % (4^h*64)) : Guard h r a := by
  have div := congrArg (fun z : Nat => z/4^h) same
  have rem := congrArg (fun z : Nat => z%4^h) same
  simp only [Nat.mod_mul_right_mod, Nat.mul_mod_right] at rem
  simp only [Nat.mod_mul_right_div_self] at div
  rw [Nat.mul_comm (4^h), Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < (4:Nat)))] at div
  refine ⟨center r/4^h, ?_, ?_⟩
  · have H := Nat.div_add_mod (center r) (4^h)
    rw [rem, Nat.add_zero] at H
    exact H.symm
  · rw [Nat.mul_mod, div, ← Nat.mul_mod]
    exact inverseThree h a ha

theorem crt_iff (h r a : Nat) (ha : a < 64) :
    Guard h r a ↔ center r % (4^h*64) = (4^h*(a*43^h)) % (4^h*64) := by
  refine ⟨?_,goodOfResidue h r a ha⟩
  rintro ⟨b,eq,phase⟩
  have inv : (a*43^h)%64 = b%64 := by
    calc
      (a*43^h)%64 = (43^h*((3^h*b)%64))%64 := by rw [phase,Nat.mul_comm a]
      _ = (43^h*(3^h*b))%64 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (129^h*b)%64 := by
        rw [show (129:Nat) = 3*43 by decide, Nat.mul_pow]
        ac_rfl
      _ = b%64 := by
        rw [Nat.mul_mod, pow129 h]
        simp
  rw [eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, inv]

/-- For every height there is a complete progression of parameters with
the terminal residue a. The representative is taken below its period. -/
theorem crt (h a : Nat) (ha : a < 64) : ∃ r0, r0 < 64*4^h ∧ ∀ t, Guard h (r0+(64*4^h)*t) a := by
  obtain ⟨r0, bound, H⟩ :=
    affinePowTwo 17236836690685678018 450283905890997363 (by decide)
      (2*h+6) (4^h*(a*43^h))
  rw [← scale] at bound H
  refine ⟨r0, bound, ?_⟩
  intro t
  apply goodOfResidue _ _ _ ha
  have he : center (r0+(64*4^h)*t) =
      center r0 + (4^h*64)*(450283905890997363*t) := by
    unfold center
    rw [Nat.mul_add,Nat.add_assoc]
    congr 1
    ac_rfl
  rw [he, Nat.add_mul_mod_self_left, Nat.mul_comm (4^h) 64]
  exact H

private theorem lowPrefix (r : Nat) :
    orbit (q.at (4*r)) 2 = 1+center r := by
  have book := meet_sound ⟨22982448920914237358,600378541187996484⟩ 2
    ⟨17236836690685678019,450283905890997363⟩ 0 (by decide +kernel) r
  change orbit (22982448920914237358+600378541187996484*r) 2 =
    17236836690685678019+450283905890997363*r at book
  have x : q.at (4*r) = 22982448920914237358+600378541187996484*r := by
    dsimp [q,Prog.at]; omega
  have y : 1+center r = 17236836690685678019+450283905890997363*r := by
    unfold center
    omega
  simpa only [x,y] using book

private theorem highPrefix (r : Nat) :
    orbit (9*q.at (4*r)+2) 2 = 2+3*center r := by
  have book := meet_sound ⟨206842040288228136224,5403406870691968356⟩ 2
    ⟨51710510072057034056,1350851717672992089⟩ 0 (by decide +kernel) r
  change orbit (206842040288228136224+5403406870691968356*r) 2 =
    51710510072057034056+1350851717672992089*r at book
  have x : 9*q.at (4*r)+2 = 206842040288228136224+5403406870691968356*r := by
    dsimp [q,Prog.at]; omega
  have y : 2+3*center r = 51710510072057034056+1350851717672992089*r := by
    unfold center
    omega
  simpa only [x,y] using book

private theorem terminal (z a : Nat) (ha : Terminal a) (phase : z%64=a) :
    orbit (2+3*z) 6 = orbit (1+z) 6 := by
  let k := z/64
  have eq : z=a+64*k := by
    have H := Nat.div_add_mod z 64
    dsimp [k]; omega
  unfold Terminal at ha
  rcases ha with h|h|h|h|h|h
  · have e : z=14+64*k := by omega
    rw [e, show 2+3*(14+64*k)=44+192*k by omega,
      show 1+(14+64*k)=15+64*k by omega]
    exact meet_sound ⟨44,192⟩ 6 ⟨15,64⟩ 6 (by decide +kernel) k
  · have e : z=18+64*k := by omega
    rw [e, show 2+3*(18+64*k)=56+192*k by omega,
      show 1+(18+64*k)=19+64*k by omega]
    exact meet_sound ⟨56,192⟩ 6 ⟨19,64⟩ 6 (by decide +kernel) k
  · have e : z=22+64*k := by omega
    rw [e, show 2+3*(22+64*k)=68+192*k by omega,
      show 1+(22+64*k)=23+64*k by omega]
    exact meet_sound ⟨68,192⟩ 6 ⟨23,64⟩ 6 (by decide +kernel) k
  · have e : z=34+64*k := by omega
    rw [e, show 2+3*(34+64*k)=104+192*k by omega,
      show 1+(34+64*k)=35+64*k by omega]
    exact meet_sound ⟨104,192⟩ 6 ⟨35,64⟩ 6 (by decide +kernel) k
  · have e : z=50+64*k := by omega
    rw [e, show 2+3*(50+64*k)=152+192*k by omega,
      show 1+(50+64*k)=51+64*k by omega]
    exact meet_sound ⟨152,192⟩ 6 ⟨51,64⟩ 6 (by decide +kernel) k
  · have e : z=54+64*k := by omega
    rw [e, show 2+3*(54+64*k)=164+192*k by omega,
      show 1+(54+64*k)=55+64*k by omega]
    exact meet_sound ⟨164,192⟩ 6 ⟨55,64⟩ 6 (by decide +kernel) k
theorem heightMeet (h r z : Nat) (hz : Terminal z) (good : Guard h r z) :
    orbit (Y (a.at (4*r))) (58+2*h) =
      orbit (Y (j.at (4*r))) (47+2*h) := by
  obtain ⟨b,eq,phase⟩ := good
  calc
    orbit (Y (a.at (4*r))) (58+2*h) = orbit (2+3*(3^h*b)) 6 := by
      rw [show 58+2*h=50+(2+(2*h+6)) by omega, orbit_add, yOrigin,
        orbit_add, highPrefix, eq, orbit_add, (normalize h b).2]
    _ = orbit (1+3^h*b) 6 := terminal _ z hz phase
    _ = orbit (Y (j.at (4*r))) (47+2*h) := by
      rw [show 47+2*h=39+(2+(2*h+6)) by omega, orbit_add, ySource,
        orbit_add, lowPrefix, eq, orbit_add, (normalize h b).1]

theorem transfer (h r z : Nat) (hz : Terminal z) (good : Guard h r z) (src : Transfer (j.at (4*r))) :
    Transfer (a.at (4*r)) := by
  intro conv
  have hx := (converges_shift (X (a.at (4*r))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*r))) (47+2*h)).mpr
    (src ((converges_shift (X (j.at (4*r))) 6).mp hx))
  rw [← heightMeet h r z hz good] at hy
  exact (converges_shift (Y (a.at (4*r))) (58+2*h)).mp hy

private theorem previousCutOff (h r z : Nat) (positive : 1 ≤ h) (good : Guard h r z) :
    ¬ R370Y58232.Cut (a.at (4*r)) := by
  rintro ⟨u,eq⟩
  have rep : r = 64*u := by
    dsimp only [a,R370Y58232.a,Prog.at] at eq
    omega
  have oldMod : center r % 4 = 2 := by
    rw [rep]
    unfold center
    omega
  obtain ⟨b,he,_⟩ := good
  cases h with
  | zero => omega
  | succ k =>
    have div : 4 ∣ center r := by
      refine ⟨4^k*b, ?_⟩
      rw [he, Nat.pow_succ]
      ac_rfl
    have H := Nat.mod_eq_zero_of_dvd div
    omega

private theorem previousRowOff (w : Nat) : ¬R370Y58.Cut (a.at w) := by
  rintro ⟨u,eq⟩
  have p : a.at w % 2187 = 1890 := by
    dsimp [a,Prog.at]; omega
  have q : R370Y58.a.at u % 2187 = 459 := by
    dsimp [R370Y58.a,Prog.at]; omega
  rw [eq,q] at p
  contradiction

private theorem priorFresh (h r z : Nat) (positive : 1 ≤ h) (good : Guard h r z) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58HeightActive.Prior (a.at (4*r)) := by
  have old := R370Y58HeightJob106.originFresh (4*r)
  refine ⟨old.1, ?_⟩
  intro hit
  change (Job106Phase1021Gap3HeightDelta.Updated (a.at (4*r)) ∨
    R370Y58.Cut (a.at (4*r))) ∨ R370Y58232.Cut (a.at (4*r)) at hit
  rcases hit with (hit | row) | zero
  · exact old.2 hit
  · exact previousRowOff (4*r) row
  · exact previousCutOff h r z positive good zero

private theorem oddThree (h : Nat) : 3^h % 2 = 1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem factor (h b : Nat) (hm : (3^h*b)%64%4 = 2) :
    ∃ d, d%2=1 ∧ 4^h*b=2^(2*h+1)*d := by
  have he : (3^h*b)%4=2 := by simpa only [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 64)] using hm
  have ho : 3^h%4%2=1 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] using oddThree h
  rw [Nat.mul_mod] at he
  have hb : b%4=2 := by
    have hl := Nat.mod_lt (3^h) (by decide : 0<4)
    have hr := Nat.mod_lt b (by decide : 0<4)
    have left : 3^h%4=1 ∨ 3^h%4=3 := by omega
    rcases left with H|H <;> rw [H] at he <;> omega
  refine ⟨b/2, by omega, ?_⟩
  have eq : b=2*(b/2) := by omega
  rw [Nat.pow_succ, Nat.pow_mul, show (2:Nat)^2=4 by decide]
  calc
    4^h*b = 4^h*(2*(b/2)) := congrArg (fun x => 4^h*x) eq
    _ = _ := by ac_rfl

theorem heightUnique (h r z k m : Nat) (g : Guard h r z) (g' : Guard k r m)
    (hz : z%4=2) (hm : m%4=2) : h=k := by
  obtain ⟨b,eq,p⟩ := g
  obtain ⟨c,eq',p'⟩ := g'
  obtain ⟨d,hd,ed⟩ := factor h b (by rw [p]; exact hz)
  obtain ⟨e,he,ee⟩ := factor k c (by rw [p']; exact hm)
  have H := Base0K1L15.uniqueOddPow _ _ _ _ hd he (ed.symm.trans (eq.symm.trans (eq'.trans ee)))
  omega

theorem notGood (h r z : Nat) (hz : Terminal z) (g : Guard h r z) (k : Nat) :
    ¬Good k r := by
  intro old
  have phase : z%4=2 := by unfold Terminal at hz; omega
  have hk := heightUnique h r z k 2 g old phase (by decide)
  subst k
  obtain ⟨b,eq,p⟩ := g
  obtain ⟨c,eq',p'⟩ := old
  have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4) (n:=h)) (eq.symm.trans eq')
  rw [same,p'] at p
  unfold Terminal at hz
  omega

def Cut (i : Nat) : Prop :=
  ∃ h r z : Nat, 1 ≤ h ∧ Terminal z ∧ Guard h r z ∧ i=a.at (4*r)

def Updated (i : Nat) : Prop := R370Y58HeightActive.Updated i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem originFresh (h r z : Nat) (hp : 1≤h) (hz : Terminal z) (g : Guard h r z) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58HeightActive.Updated (a.at (4*r)) := by
  have H := priorFresh h r z hp g
  refine ⟨H.1, ?_⟩
  rintro (old | ⟨k,s,_,good,eq⟩)
  · exact H.2 old
  · have hs : r=s := by dsimp [a,Prog.at] at eq; omega
    subst s
    exact notGood h r z hz g k good

theorem sourceRetained (w : Nat) : LiveNow (j.at w) ∧ ¬Updated (j.at w) := by
  refine ⟨sourceLive w, ?_⟩
  have off : ∀ r, j.at w ≠ a.at (4*r) := by
    intro r eq
    have H := jPhase w
    rw [eq,aPhase] at H
    contradiction
  rintro ((old | ⟨_,r,_,_,eq⟩) | ⟨_,r,_,_,_,_,eq⟩)
  · exact R370Y58HeightActive.sourceRetained w old
  · exact off r eq
  · exact off r eq

theorem everyHeight (h z : Nat) (hp : 1≤h) (hz : Terminal z) :
    ∃ r0, r0 < 64*4^h ∧ ∀ t, Cut (a.at (4*(r0+(64*4^h)*t))) := by
  have lt : z<64 := by unfold Terminal at hz; omega
  obtain ⟨r0,bound,all⟩ := crt h z lt
  exact ⟨r0,bound,fun t => ⟨h,_,z,hp,hz,all t,rfl⟩⟩

theorem remaining_iff : R370Y58HeightActive.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun hit => outside (.inl hit))
  · intro ext i live outside
    by_cases hit : Cut i
    · obtain ⟨h,r,z,_,hz,g,rfl⟩ := hit
      have H := sourceRetained (4*r)
      exact transfer h r z hz g (ext _ H.1 H.2)
    · exact ext i live (fun H => H.elim outside hit)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬R370Y58HeightActive.Updated i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,notOld,old|hit⟩
    · exact (notOld old).elim
    · exact hit
  · rintro ⟨h,r,z,hp,hz,g,rfl⟩
    have H := originFresh h r z hp hz g
    exact ⟨H.1,H.2,.inr ⟨h,r,z,hp,hz,g,rfl⟩⟩

theorem witness :
    LiveNow 3081275607804113058813 ∧ ¬R370Y58HeightActive.Updated 3081275607804113058813 ∧
      Updated 3081275607804113058813 := by
  apply (exact_delta _).mpr
  exact ⟨1,66,14,by decide,Or.inl rfl,⟨11738893619872875994,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩

end R370Y58Complement
