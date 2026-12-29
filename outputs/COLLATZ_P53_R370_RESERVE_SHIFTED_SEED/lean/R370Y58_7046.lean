import R370Y58Return1414

namespace R370Y58_7046
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock R370Y58Height
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def Guard (h r : Nat) : Prop :=
  ∃ b : Nat, center r = 4^h*b ∧ (3^h*b)%8192=7046

theorem crt (h : Nat) :
    ∃ r0, r0<4^h*8192 ∧ ∀ t, Guard h (r0+(4^h*8192)*t) := by
  exact R370Y58Return1414.affineCRT 17236836690685678018 450283905890997363
    h 13 7046 (by decide) (by decide)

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

private theorem terminal (m : Nat) (phase : m%8192=7046) :
    orbit (2+3*m) 13 = orbit (1+m) 13 := by
  let s := m/8192
  have eq : m=7046+8192*s := by
    have H := Nat.div_add_mod m 8192
    dsimp [s]; omega
  rw [eq,show 2+3*(7046+8192*s)=21140+24576*s by omega,
    show 1+(7046+8192*s)=7047+8192*s by omega]
  exact meet_sound ⟨21140,24576⟩ 13 ⟨7047,8192⟩ 13 (by decide +kernel) s

theorem heightMeet (h r : Nat) (g : Guard h r) :
    orbit (Y (a.at (4*r))) (65+2*h) =
      orbit (Y (j.at (4*r))) (54+2*h) := by
  obtain ⟨b,eq,phase⟩ := g
  calc
    orbit (Y (a.at (4*r))) (65+2*h) = orbit (2+3*(3^h*b)) 13 := by
      rw [show 65+2*h=50+(2+(2*h+13)) by omega,orbit_add,yOrigin,
        orbit_add,highPrefix,eq,orbit_add,(normalize h b).2]
    _ = orbit (1+3^h*b) 13 := terminal _ phase
    _ = orbit (Y (j.at (4*r))) (54+2*h) := by
      rw [show 54+2*h=39+(2+(2*h+13)) by omega,orbit_add,ySource,
        orbit_add,lowPrefix,eq,orbit_add,(normalize h b).1]

theorem transfer (h r : Nat) (g : Guard h r)
    (src : Transfer (j.at (4*r))) : Transfer (a.at (4*r)) := by
  intro conv
  have hx := (converges_shift (X (a.at (4*r))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*r))) (54+2*h)).mpr
    (src ((converges_shift (X (j.at (4*r))) 6).mp hx))
  rw [← heightMeet h r g] at hy
  exact (converges_shift (Y (a.at (4*r))) (65+2*h)).mp hy

theorem outerGuard (h r : Nat) (g : Guard h r) : R370Y58Residue6.Guard h r 902 := by
  obtain ⟨b,eq,m⟩ := g
  refine ⟨b,eq,?_⟩
  have H := congrArg (fun n : Nat => n%2048) m
  change (3^h*b%8192)%2048=7046%2048 at H
  rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 8192)] at H
  exact H

private theorem previousCutOff (h r z : Nat) (positive : 1 ≤ h) (good : R370Y58Residue6.Guard h r z) :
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

private theorem priorFresh (h r z : Nat) (positive : 1 ≤ h) (good : R370Y58Residue6.Guard h r z) :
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

theorem guard64 (h r : Nat) (g : R370Y58Residue6.Guard h r 902) : R370Y58Complement.Guard h r 6 := by
  obtain ⟨b,eq,p⟩ := g
  refine ⟨b,eq,?_⟩
  have t := congrArg (fun x : Nat => x%64) p
  change (3^h*b % 2048)%64 = 902%64 at t
  rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2048)] at t
  exact t

private theorem guardDistinct (h r k z : Nat) (g : R370Y58Residue6.Guard h r 902)
    (g' : R370Y58Complement.Guard k r z) (hz : z%4=2) : z=6 := by
  have g6 := guard64 h r g
  have hk := R370Y58Complement.heightUnique h r 6 k z g6 g' (by decide) hz
  subst k
  obtain ⟨b,eq,p⟩ := g6
  obtain ⟨c,eq',p'⟩ := g'
  have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4) (n:=h)) (eq.symm.trans eq')
  rw [same,p'] at p
  exact p

private theorem heightFresh (h r : Nat) (hp : 1≤h) (g : R370Y58Residue6.Guard h r 902) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58HeightActive.Updated (a.at (4*r)) := by
  have H := priorFresh h r 902 hp g
  refine ⟨H.1, ?_⟩
  rintro (old | ⟨k,s,_,good,eq⟩)
  · exact H.2 old
  · have hs : r=s := by dsimp [a,Prog.at] at eq; omega
    subst s
    have e := guardDistinct h r k 2 g good (by decide)
    omega

private theorem beforeResidue6 (h r : Nat) (hp : 1≤h) (g : R370Y58Residue6.Guard h r 902) :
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


private theorem beforeReturn (h r : Nat) (hp : 1≤h) (g : Guard h r) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58Residue6.Updated (a.at (4*r)) := by
  have outer := outerGuard h r g
  have H := beforeResidue6 h r hp outer
  refine ⟨H.1,?_⟩
  rintro (old | ⟨k,s,_,cut,eq⟩)
  · exact H.2 old
  · have hs : r=s := by dsimp [a,Prog.at] at eq; omega
    subst s
    have hk := R370Y58Complement.heightUnique h r 6 k 6
      (guard64 h r outer) (R370Y58Residue6.guard64 k r cut) (by decide) (by decide)
    subst k
    obtain ⟨b,eb,pb⟩ := outer
    obtain ⟨c,ec,pc⟩ := cut
    have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4) (n:=h)) (eb.symm.trans ec)
    rw [same,pc] at pb
    contradiction

theorem originFresh (h r : Nat) (hp : 1≤h) (g : Guard h r) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58Return1414.Updated (a.at (4*r)) := by
  have H := beforeReturn h r hp g
  have outer := outerGuard h r g
  refine ⟨H.1,?_⟩
  rintro (old | ⟨k,l,s,z,_,_,guard,eq⟩)
  · exact H.2 old
  · have hs : r=s := by dsimp [a,Prog.at] at eq; omega
    subst s
    have active := R370Y58Return1414.outerGuard k l r z guard
    have hk := R370Y58Complement.heightUnique h r 6 k 6
      (guard64 h r outer) (R370Y58Return1414.guard64 k r active) (by decide) (by decide)
    subst k
    obtain ⟨b,eb,pb⟩ := outer
    obtain ⟨c,ec,pc⟩ := active
    have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4) (n:=h)) (eb.symm.trans ec)
    rw [same,pc] at pb
    contradiction

def Cut (i : Nat) : Prop := ∃ h r : Nat, 1≤h ∧ Guard h r ∧ i=a.at (4*r)
def Updated (i : Nat) : Prop := R370Y58Return1414.Updated i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem sourceRetained (w : Nat) : LiveNow (j.at w) ∧ ¬Updated (j.at w) := by
  have H := R370Y58Return1414.sourceRetained w
  refine ⟨H.1,?_⟩
  rintro (old | ⟨_,r,_,_,eq⟩)
  · exact H.2 old
  · have p := jPhase w
    rw [eq,aPhase] at p
    contradiction

theorem everyHeight (h : Nat) (hp : 1≤h) :
    ∃ r0, r0<4^h*8192 ∧ ∀ t, Cut (a.at (4*(r0+(4^h*8192)*t))) := by
  obtain ⟨r0,hr,all⟩ := crt h
  exact ⟨r0,hr,fun t => ⟨h,_,hp,all t,rfl⟩⟩

theorem remaining_iff : R370Y58Return1414.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun hit => outside (.inl hit))
  · intro ext i live outside
    by_cases hit : Cut i
    · obtain ⟨h,r,_,g,rfl⟩ := hit
      have H := sourceRetained (4*r)
      exact transfer h r g (ext _ H.1 H.2)
    · exact ext i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Y58Return1414.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬R370Y58Return1414.Updated i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,notOld,old|hit⟩
    · exact (notOld old).elim
    · exact hit
  · rintro ⟨h,r,hp,g,rfl⟩
    have H := originFresh h r hp g
    exact ⟨H.1,H.2,.inr ⟨h,r,hp,g,rfl⟩⟩

theorem witness :
    LiveNow 85343233767819175787517 ∧ ¬R370Y58Return1414.Updated 85343233767819175787517 ∧
      Updated 85343233767819175787517 := by
  apply (exact_delta _).mpr
  exact ⟨1,2850,by decide,⟨325136492120007040642,by decide +kernel,by decide +kernel⟩,by decide +kernel⟩

end R370Y58_7046
