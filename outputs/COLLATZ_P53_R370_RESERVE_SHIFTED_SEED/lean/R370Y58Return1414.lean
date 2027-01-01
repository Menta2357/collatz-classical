import R370Y58Residue6

namespace R370Y58Return1414
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock R370Y58Height
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def Terminal (z : Nat) : Prop := z=2 ∨ R370Y58Complement.Terminal z
def Guard (h l r z : Nat) : Prop :=
  ∃ b u d : Nat, center r=4^h*b ∧ 3^h*b=5510+8192*u ∧
    163+243*u=4^l*d ∧ (3^l*d)%64=z

private theorem oddThree (h : Nat) : 3^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- Lift an affine congruence through a layer of 4 and its multiplier 3. -/
theorem affineCRT (C D h k z : Nat) (odd : D%2=1) (lt : z<2^k) :
    ∃ r0, r0<4^h*2^k ∧ ∀ t, ∃ b, C+D*(r0+(4^h*2^k)*t)=4^h*b ∧
      (3^h*b)%2^k=z := by
  obtain ⟨v,_,inv⟩ := affinePowTwo 0 (3^h) (oddThree h) k z
  rw [Nat.zero_add,Nat.mod_eq_of_lt lt] at inv
  have scale : 4^h*2^k=2^(2*h+k) := by
    rw [show (4:Nat)=2^2 by decide, ← Nat.pow_mul, ← Nat.pow_add]
  obtain ⟨r0,hr,phase⟩ := affinePowTwo C D odd (2*h+k) (4^h*v)
  rw [← scale] at hr phase
  refine ⟨r0,hr,?_⟩
  intro t
  let x := C+D*(r0+(4^h*2^k)*t)
  have ex : x=C+D*r0+(4^h*2^k)*(D*t) := by
    dsimp [x]
    rw [Nat.mul_add,Nat.add_assoc]
    congr 1
    ac_rfl
  have same : x%(4^h*2^k)=(4^h*v)%(4^h*2^k) := by
    rw [ex,Nat.add_mul_mod_self_left,phase]
  have div := congrArg (fun z : Nat => z/4^h) same
  have rem := congrArg (fun z : Nat => z%4^h) same
  simp only [Nat.mod_mul_right_mod,Nat.mul_mod_right] at rem
  simp only [Nat.mod_mul_right_div_self] at div
  rw [Nat.mul_comm (4^h), Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0<4))] at div
  refine ⟨x/4^h,?_,?_⟩
  · have H := Nat.div_add_mod x (4^h)
    rw [rem,Nat.add_zero] at H
    exact H.symm
  · rw [Nat.mul_mod,div,← Nat.mul_mod]
    exact inv

theorem crt (h l z : Nat) (hz : z<64) :
    ∃ r0, r0<4^h*2^(2*l+19) ∧ ∀ t, Guard h l (r0+(4^h*2^(2*l+19))*t) z := by
  obtain ⟨u0,hu,U⟩ := affineCRT 163 243 l 6 z (by decide) hz
  have scale : 8192*(4^l*64)=2^(2*l+19) := by
    rw [show (4:Nat)=2^2 by decide, ← Nat.pow_mul, show (64:Nat)=2^6 by decide,
      ← Nat.pow_add, show (8192:Nat)=2^13 by decide, ← Nat.pow_add]
    congr 1
    omega
  have bound : 5510+8192*u0<2^(2*l+19) := by rw [← scale]; omega
  obtain ⟨r0,hr,R⟩ := affineCRT 17236836690685678018 450283905890997363
    h (2*l+19) (5510+8192*u0) (by decide) bound
  refine ⟨r0,hr,?_⟩
  intro t
  obtain ⟨b,eq,mod⟩ := R t
  let v := (3^h*b)/2^(2*l+19)
  have em : 3^h*b=5510+8192*(u0+(4^l*64)*v) := by
    have H := Nat.div_add_mod (3^h*b) (2^(2*l+19))
    rw [mod] at H
    change 2^(2*l+19)*v+(5510+8192*u0)=3^h*b at H
    rw [← H, ← scale,Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  obtain ⟨d,ec,phase⟩ := U v
  exact ⟨b,_,d,eq,em,ec,phase⟩

private theorem terminal (m z : Nat) (hz : Terminal z) (phase : m%64=z) :
    orbit (2+3*m) 6 = orbit (1+m) 6 := by
  let k := m/64
  have eq : m=z+64*k := by
    have H := Nat.div_add_mod m 64
    dsimp [k]; omega
  rcases hz with hz|hz
  · rw [hz] at eq
    rw [eq,show 2+3*(2+64*k)=8+192*k by omega,show 1+(2+64*k)=3+64*k by omega]
    exact meet_sound ⟨8,192⟩ 6 ⟨3,64⟩ 6 (by decide +kernel) k
  · unfold R370Y58Complement.Terminal at hz
    rcases hz with e|e|e|e|e|e
    · rw [e] at eq
      rw [eq,show 2+3*(14+64*k)=44+192*k by omega,
        show 1+(14+64*k)=15+64*k by omega]
      exact meet_sound ⟨44,192⟩ 6 ⟨15,64⟩ 6 (by decide +kernel) k
    · rw [e] at eq
      rw [eq,show 2+3*(18+64*k)=56+192*k by omega,
        show 1+(18+64*k)=19+64*k by omega]
      exact meet_sound ⟨56,192⟩ 6 ⟨19,64⟩ 6 (by decide +kernel) k
    · rw [e] at eq
      rw [eq,show 2+3*(22+64*k)=68+192*k by omega,
        show 1+(22+64*k)=23+64*k by omega]
      exact meet_sound ⟨68,192⟩ 6 ⟨23,64⟩ 6 (by decide +kernel) k
    · rw [e] at eq
      rw [eq,show 2+3*(34+64*k)=104+192*k by omega,
        show 1+(34+64*k)=35+64*k by omega]
      exact meet_sound ⟨104,192⟩ 6 ⟨35,64⟩ 6 (by decide +kernel) k
    · rw [e] at eq
      rw [eq,show 2+3*(50+64*k)=152+192*k by omega,
        show 1+(50+64*k)=51+64*k by omega]
      exact meet_sound ⟨152,192⟩ 6 ⟨51,64⟩ 6 (by decide +kernel) k
    · rw [e] at eq
      rw [eq,show 2+3*(54+64*k)=164+192*k by omega,
        show 1+(54+64*k)=55+64*k by omega]
      exact meet_sound ⟨164,192⟩ 6 ⟨55,64⟩ 6 (by decide +kernel) k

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

theorem returnLow (u : Nat) :
    orbit (1+(5510+8192*u)) 13 = 1+(163+243*u) := by
  rw [show 1+(5510+8192*u)=5511+8192*u by omega,
    show 1+(163+243*u)=164+243*u by omega]
  exact meet_sound ⟨5511,8192⟩ 13 ⟨164,243⟩ 0 (by decide +kernel) u

theorem returnHigh (u : Nat) :
    orbit (2+3*(5510+8192*u)) 13 = 2+3*(163+243*u) := by
  rw [show 2+3*(5510+8192*u)=16532+24576*u by omega,
    show 2+3*(163+243*u)=491+729*u by omega]
  exact meet_sound ⟨16532,24576⟩ 13 ⟨491,729⟩ 0 (by decide +kernel) u

theorem heightMeet (h l r z : Nat) (hz : Terminal z) (g : Guard h l r z) :
    orbit (Y (a.at (4*r))) (71+2*h+2*l) =
      orbit (Y (j.at (4*r))) (60+2*h+2*l) := by
  obtain ⟨b,u,d,eq,m,c,p⟩ := g
  calc
    orbit (Y (a.at (4*r))) (71+2*h+2*l) = orbit (2+3*(3^l*d)) 6 := by
      rw [show 71+2*h+2*l=50+(2+(2*h+(13+(2*l+6)))) by omega,
        orbit_add,yOrigin,orbit_add,highPrefix,eq,orbit_add,(normalize h b).2,
        m,orbit_add,returnHigh,c,orbit_add,(normalize l d).2]
    _ = orbit (1+3^l*d) 6 := terminal _ _ hz p
    _ = orbit (Y (j.at (4*r))) (60+2*h+2*l) := by
      rw [show 60+2*h+2*l=39+(2+(2*h+(13+(2*l+6)))) by omega,
        orbit_add,ySource,orbit_add,lowPrefix,eq,orbit_add,(normalize h b).1,
        m,orbit_add,returnLow,c,orbit_add,(normalize l d).1]

theorem transfer (h l r z : Nat) (hz : Terminal z) (g : Guard h l r z)
    (src : Transfer (j.at (4*r))) : Transfer (a.at (4*r)) := by
  intro conv
  have hx := (converges_shift (X (a.at (4*r))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*r))) (60+2*h+2*l)).mpr
    (src ((converges_shift (X (j.at (4*r))) 6).mp hx))
  rw [← heightMeet h l r z hz g] at hy
  exact (converges_shift (Y (a.at (4*r))) (71+2*h+2*l)).mp hy

theorem outerGuard (h l r z : Nat) (g : Guard h l r z) : R370Y58Residue6.Guard h r 1414 := by
  obtain ⟨b,u,_,eq,m,_,_⟩ := g
  exact ⟨b,eq,by rw [m]; omega⟩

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

theorem guard64 (h r : Nat) (g : R370Y58Residue6.Guard h r 1414) : R370Y58Complement.Guard h r 6 := by
  obtain ⟨b,eq,p⟩ := g
  refine ⟨b,eq,?_⟩
  have t := congrArg (fun x : Nat => x%64) p
  change (3^h*b % 2048)%64 = 1414%64 at t
  rw [Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2048)] at t
  exact t

private theorem guardDistinct (h r k z : Nat) (g : R370Y58Residue6.Guard h r 1414)
    (g' : R370Y58Complement.Guard k r z) (hz : z%4=2) : z=6 := by
  have g6 := guard64 h r g
  have hk := R370Y58Complement.heightUnique h r 6 k z g6 g' (by decide) hz
  subst k
  obtain ⟨b,eq,p⟩ := g6
  obtain ⟨c,eq',p'⟩ := g'
  have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<4) (n:=h)) (eq.symm.trans eq')
  rw [same,p'] at p
  exact p

private theorem heightFresh (h r : Nat) (hp : 1≤h) (g : R370Y58Residue6.Guard h r 1414) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58HeightActive.Updated (a.at (4*r)) := by
  have H := priorFresh h r 1414 hp g
  refine ⟨H.1, ?_⟩
  rintro (old | ⟨k,s,_,good,eq⟩)
  · exact H.2 old
  · have hs : r=s := by dsimp [a,Prog.at] at eq; omega
    subst s
    have e := guardDistinct h r k 2 g good (by decide)
    omega

private theorem beforeResidue6 (h r : Nat) (hp : 1≤h) (g : R370Y58Residue6.Guard h r 1414) :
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


theorem originFresh (h l r z : Nat) (hp : 1≤h) (g : Guard h l r z) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58Residue6.Updated (a.at (4*r)) := by
  have outer := outerGuard h l r z g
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

def Cut (i : Nat) : Prop :=
  ∃ h l r z : Nat, 1≤h ∧ Terminal z ∧ Guard h l r z ∧ i=a.at (4*r)
def Updated (i : Nat) : Prop := R370Y58Residue6.Updated i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem sourceRetained (w : Nat) : LiveNow (j.at w) ∧ ¬Updated (j.at w) := by
  have H := R370Y58Residue6.sourceRetained w
  refine ⟨H.1,?_⟩
  rintro (old | ⟨_,_,r,_,_,_,_,eq⟩)
  · exact H.2 old
  · have p := jPhase w
    rw [eq,aPhase] at p
    contradiction

theorem everyHeight (h l z : Nat) (hp : 1≤h) (hz : Terminal z) :
    ∃ r0, r0<4^h*2^(2*l+19) ∧ ∀ t, Cut (a.at (4*(r0+(4^h*2^(2*l+19))*t))) := by
  have bound : z<64 := by unfold Terminal R370Y58Complement.Terminal at hz; omega
  obtain ⟨r0,hr,all⟩ := crt h l z bound
  exact ⟨r0,hr,fun t => ⟨h,l,_,z,hp,hz,all t,rfl⟩⟩

theorem remaining_iff : R370Y58Residue6.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun hit => outside (.inl hit))
  · intro ext i live outside
    by_cases hit : Cut i
    · obtain ⟨h,l,r,z,_,hz,g,rfl⟩ := hit
      have H := sourceRetained (4*r)
      exact transfer h l r z hz g (ext _ H.1 H.2)
    · exact ext i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Y58Residue6.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬R370Y58Residue6.Updated i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,notOld,old|hit⟩
    · exact (notOld old).elim
    · exact hit
  · rintro ⟨h,l,r,z,hp,hz,g,rfl⟩
    have H := originFresh h l r z hp g
    exact ⟨H.1,H.2,.inr ⟨h,l,r,z,hp,hz,g,rfl⟩⟩

theorem witness :
    LiveNow 12974941091668110384036861 ∧ ¬R370Y58Residue6.Updated 12974941091668110384036861 ∧
      Updated 12974941091668110384036861 := by
  apply (exact_delta _).mpr
  exact ⟨1,0,439074,2,by decide,Or.inl rfl,
    ⟨49431298132968615459970,18102282031116436325,4398854533561294027138,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel⟩,by decide +kernel⟩

end R370Y58Return1414
