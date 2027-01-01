import R370Y58ComplementRebase
import Base0K1L15
namespace R370Y58Residue6
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock R370Y58Height
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def Guard (h r z : Nat) : Prop :=
  ∃ b : Nat, center r = 4^h*b ∧ (3^h*b)%2048 = z

private theorem pow2049 (h : Nat) : (2049^h)%2048 = 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem inverseThree (h a : Nat) (ha : a < 2048) : (3^h * (a * 683^h))%2048 = a := by
  rw [show 3^h * (a * 683^h) = a * 2049^h by
    rw [show (2049:Nat) = 3*683 by decide, Nat.mul_pow]
    ac_rfl]
  rw [Nat.mul_mod, pow2049 h, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt ha]

private theorem scale (h : Nat) : 2048 * 4^h = 2^(2*h+11) := by
  rw [show (4:Nat) = 2^2 by decide, ← Nat.pow_mul, Nat.pow_add]
  rw [show (2048:Nat) = 2^11 by decide, Nat.mul_comm]

private theorem goodOfResidue (h r a : Nat) (ha : a < 2048)
    (same : center r % (4^h*2048) = (4^h*(a*683^h)) % (4^h*2048)) : Guard h r a := by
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

theorem crt_iff (h r a : Nat) (ha : a < 2048) :
    Guard h r a ↔ center r % (4^h*2048) = (4^h*(a*683^h)) % (4^h*2048) := by
  refine ⟨?_,goodOfResidue h r a ha⟩
  rintro ⟨b,eq,phase⟩
  have inv : (a*683^h)%2048 = b%2048 := by
    calc
      (a*683^h)%2048 = (683^h*((3^h*b)%2048))%2048 := by rw [phase,Nat.mul_comm a]
      _ = (683^h*(3^h*b))%2048 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (2049^h*b)%2048 := by
        rw [show (2049:Nat) = 3*683 by decide, Nat.mul_pow]
        ac_rfl
      _ = b%2048 := by
        rw [Nat.mul_mod, pow2049 h]
        simp
  rw [eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, inv]

/-- For every height there is a complete progression of parameters with
the terminal residue a. The representative is taken below its period. -/
theorem crt (h a : Nat) (ha : a < 2048) : ∃ r0, r0 < 2048*4^h ∧ ∀ t, Guard h (r0+(2048*4^h)*t) a := by
  obtain ⟨r0, bound, H⟩ :=
    affinePowTwo 17236836690685678018 450283905890997363 (by decide)
      (2*h+11) (4^h*(a*683^h))
  rw [← scale] at bound H
  refine ⟨r0, bound, ?_⟩
  intro t
  apply goodOfResidue _ _ _ ha
  have he : center (r0+(2048*4^h)*t) =
      center r0 + (4^h*2048)*(450283905890997363*t) := by
    unfold center
    rw [Nat.mul_add,Nat.add_assoc]
    congr 1
    ac_rfl
  rw [he, Nat.add_mul_mod_self_left, Nat.mul_comm (4^h) 2048]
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

private theorem terminal (m : Nat) (phase : m%2048=390) :
    orbit (2+3*m) 11 = orbit (1+m) 11 := by
  let s := m/2048
  have eq : m=390+2048*s := by
    have H := Nat.div_add_mod m 2048
    dsimp [s]; omega
  rw [eq, show 2+3*(390+2048*s)=1172+6144*s by omega,
    show 1+ (390+2048*s)=391+2048*s by omega]
  exact meet_sound ⟨1172,6144⟩ 11 ⟨391,2048⟩ 11 (by decide +kernel) s

theorem heightMeet (h r : Nat) (good : Guard h r 390) :
    orbit (Y (a.at (4*r))) (63+2*h) =
      orbit (Y (j.at (4*r))) (52+2*h) := by
  obtain ⟨b,eq,phase⟩ := good
  calc
    orbit (Y (a.at (4*r))) (63+2*h) = orbit (2+3*(3^h*b)) 11 := by
      rw [show 63+2*h=50+(2+(2*h+11)) by omega, orbit_add, yOrigin,
        orbit_add, highPrefix, eq, orbit_add, (normalize h b).2]
    _ = orbit (1+3^h*b) 11 := terminal _ phase
    _ = orbit (Y (j.at (4*r))) (52+2*h) := by
      rw [show 52+2*h=39+(2+(2*h+11)) by omega, orbit_add, ySource,
        orbit_add, lowPrefix, eq, orbit_add, (normalize h b).1]

theorem transfer (h r : Nat) (good : Guard h r 390) (src : Transfer (j.at (4*r))) :
    Transfer (a.at (4*r)) := by
  intro conv
  have hx := (converges_shift (X (a.at (4*r))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*r))) (52+2*h)).mpr
    (src ((converges_shift (X (j.at (4*r))) 6).mp hx))
  rw [← heightMeet h r good] at hy
  exact (converges_shift (Y (a.at (4*r))) (63+2*h)).mp hy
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

theorem guard64 (h r : Nat) (g : Guard h r 390) : R370Y58Complement.Guard h r 6 := by
  obtain ⟨b,eq,p⟩ := g
  refine ⟨b,eq,?_⟩
  have t := congrArg (fun x : Nat => x%64) p
  change (3^h*b % 2048)%64 = 390%64 at t
  rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2048)] at t
  exact t

private theorem guardDistinct (h r k z : Nat) (g : Guard h r 390)
    (g' : R370Y58Complement.Guard k r z) (hz : z%4=2) : z=6 := by
  have g6 := guard64 h r g
  have hk := R370Y58Complement.heightUnique h r 6 k z g6 g' (by decide) hz
  subst k
  obtain ⟨b,eq,p⟩ := g6
  obtain ⟨c,eq',p'⟩ := g'
  have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4) (n:=h)) (eq.symm.trans eq')
  rw [same,p'] at p
  exact p

private theorem heightFresh (h r : Nat) (hp : 1≤h) (g : Guard h r 390) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58HeightActive.Updated (a.at (4*r)) := by
  have H := priorFresh h r 390 hp g
  refine ⟨H.1, ?_⟩
  rintro (old | ⟨k,s,_,good,eq⟩)
  · exact H.2 old
  · have hs : r=s := by dsimp [a,Prog.at] at eq; omega
    subst s
    have e := guardDistinct h r k 2 g good (by decide)
    omega

theorem originFresh (h r : Nat) (hp : 1≤h) (g : Guard h r 390) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58ComplementRebase.Updated (a.at (4*r)) := by
  have H := heightFresh h r hp g
  refine ⟨H.1, ?_⟩
  rintro ((old | added) | ⟨k,s,z,_,hz,good,eq⟩)
  · exact H.2 old
  · have x := R370Y58ComplementRebase.supportResidue _ added.1
    rw [R370Y58HeightJob106.originResidue] at x
    contradiction
  · have hs : r=s := by dsimp [a,Prog.at] at eq; omega
    subst s
    have zmod : z%4=2 := by unfold R370Y58Complement.Terminal at hz; omega
    have e := guardDistinct h r k z g good zmod
    unfold R370Y58Complement.Terminal at hz
    omega

def Cut (i : Nat) : Prop := ∃ h r : Nat, 1 ≤ h ∧ Guard h r 390 ∧ i=a.at (4*r)
def Updated (i : Nat) : Prop := R370Y58ComplementRebase.Updated i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem sourceRetained (w : Nat) : LiveNow (j.at w) ∧ ¬Updated (j.at w) := by
  have H := R370Y58ComplementRebase.sourceRetained w
  refine ⟨H.1, ?_⟩
  rintro (old | ⟨_,r,_,_,eq⟩)
  · exact H.2 old
  · have p := jPhase w
    rw [eq,aPhase] at p
    contradiction

theorem everyHeight (h : Nat) (hp : 1≤h) :
    ∃ r0, r0 < 2048*4^h ∧ ∀ t, Cut (a.at (4*(r0+(2048*4^h)*t))) := by
  obtain ⟨r0,bound,all⟩ := crt h 390 (by decide)
  exact ⟨r0,bound,fun t => ⟨h,_,hp,all t,rfl⟩⟩

theorem remaining_iff : R370Y58ComplementRebase.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun hit => outside (.inl hit))
  · intro ext i live outside
    by_cases hit : Cut i
    · obtain ⟨h,r,_,g,rfl⟩ := hit
      have H := sourceRetained (4*r)
      exact transfer h r g (ext _ H.1 H.2)
    · exact ext i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Y58ComplementRebase.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬R370Y58ComplementRebase.Updated i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,notOld,old|hit⟩
    · exact (notOld old).elim
    · exact hit
  · rintro ⟨h,r,hp,g,rfl⟩
    have H := originFresh h r hp g
    exact ⟨H.1,H.2,.inr ⟨h,r,hp,g,rfl⟩⟩

theorem witness : LiveNow 24828689834014991711229 ∧
    ¬R370Y58ComplementRebase.Updated 24828689834014991711229 ∧ Updated 24828689834014991711229 := by
  apply (exact_delta _).mpr
  exact ⟨1,802,by decide,⟨94591132303816390786,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩
end R370Y58Residue6
