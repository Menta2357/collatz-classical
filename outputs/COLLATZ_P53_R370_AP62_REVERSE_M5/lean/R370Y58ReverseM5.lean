import R370Y58AP62

namespace R370Y58ReverseM5
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted R370Y58Height
open R370ReserveXVetoAP62 (modulus orbitMod clearSeed excludeCongruent)
open TerrasClock (orbit orbit_add)
set_option maxHeartbeats 500000
set_option maxRecDepth 65536

def A0 : Nat := 186515986907148046040061
def J0 : Nat := 22130558993377429290885

def r (n : Nat) := 6274+modulus*n
def apA (n : Nat) := a.at (4*r n)
def apJ (n : Nat) := j.at (4*r n)

private def b (n : Nat) := 710579515562700783370+3688725757059050397696*((modulus/32768)*n)
private def u (n : Nat) := 66616829584003198441+345818039724285974784*((modulus/32768)*n)

private theorem rForm (n : Nat) : r n=6274+32768*((modulus/32768)*n) := by
  unfold r
  rw [←Nat.mul_assoc,show 32768*(modulus/32768)=modulus by decide +kernel]

private theorem centerForm (n : Nat) : center (r n)=4*b n := by
  rw [rForm]
  unfold center b
  omega

private theorem residue (n : Nat) : (3*b n)%64=30 := by unfold b; omega

theorem reverseCuts (m u z w : Nat) (hm : 2≤m) (pos : 0<u)
    (eq : z+2=2^m*u) (phase : 3^(m-1)*u=4*w+1) :
    orbit (1+z) (m+2)=9*w+2 ∧ orbit (2+3*z) (m+2)=w := by
  have ea : 3^m*u=3*(4*w+1) := by
    conv => lhs; lhs; rw [show m=m-1+1 by omega,Nat.pow_succ]
    calc
      3^(m-1)*3*u=3*(3^(m-1)*u) := by ac_rfl
      _ = _ := by rw [phase]
  have low : orbit (1+z) m+1=3*(4*w+1) := by
    rw [←ea,←R370OrbitAdapter.orbit_eq]
    exact NexoTernaryHeightX.oddRun m (1+z) u (by omega)
  let W := 2^(m-2)*(3*u)
  have eW : W*4=3*(z+2) := by
    have H : 2^m=2^(m-2)*4 := by
      conv => lhs; rw [show m=m-2+2 by omega,Nat.pow_add]; rfl
    rw [eq,H]
    dsimp [W]; ac_rfl
  have wpos : 0<W := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have pre : orbit (2+3*z) 2+1=W := by
    have E : 2+3*z=4*(W-1) := by omega
    rw [E]
    have H := meet_sound ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) (W-1)
    change orbit (0+4*(W-1)) 2=0+1*(W-1) at H
    rw [Nat.zero_add,Nat.zero_add,Nat.one_mul] at H
    omega
  have high : orbit (2+3*z) m+1=4*w+1 := by
    conv => lhs; lhs; rhs; rw [show m=2+(m-2) by omega]
    rw [orbit_add,←R370OrbitAdapter.orbit_eq]
    have H := NexoTernaryHeightX.oddRun (m-2) (orbit (2+3*z) 2) (3*u) pre
    have E : 3^(m-2)*(3*u)=3^(m-1)*u := by
      rw [show m-1=m-2+1 by omega,Nat.pow_succ,Nat.mul_assoc]
    exact H.trans (E.trans phase)
  have lowEq : orbit (1+z) m=2+12*w := by omega
  have highEq : orbit (2+3*z) m=4*w := by omega
  rw [orbit_add,orbit_add,lowEq,highEq]
  constructor
  · rw [Nat.add_comm (9*w) 2]
    exact meet_sound ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) w
  · simpa only [Prog.at,Nat.zero_add,Nat.one_mul] using
      (meet_sound ⟨0,4⟩ 2 ⟨0,1⟩ 0 (by decide +kernel) w)

theorem reverseTerminal (w : Nat) (phase : w%64=46) :
    orbit (9*w+2) 6=orbit w 6 := by
  let v := w/64
  have eq : w=46+64*v := by
    have H := Nat.div_add_mod w 64
    dsimp [v]; omega
  rw [eq,show 9*(46+64*v)+2=416+576*v by omega]
  exact meet_sound ⟨416,576⟩ 6 ⟨46,64⟩ 6 (by decide +kernel) v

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

theorem reverseMeet (h r b m u w : Nat)
    (hc : center r=4^h*b) (hm : 2≤m) (pos : 0<u)
    (eq : 3^h*b+2=2^m*u) (phase : 3^(m-1)*u=4*w+1) (guard : w%64=46) :
    orbit (Y (a.at (4*r))) (60+2*h+m) =
      orbit (Y (j.at (4*r))) (49+2*h+m) := by
  obtain ⟨lo,hi⟩ := reverseCuts m u _ w hm pos eq phase
  calc
    orbit (Y (a.at (4*r))) (60+2*h+m) = orbit w 6 := by
      rw [show 60+2*h+m=50+(2+(2*h+((m+2)+6))) by omega,orbit_add,yOrigin,
        orbit_add,highPrefix,hc,orbit_add,(normalize h b).2,orbit_add,hi]
    _ = orbit (9*w+2) 6 := (reverseTerminal w guard).symm
    _ = orbit (Y (j.at (4*r))) (49+2*h+m) := by
      symm
      rw [show 49+2*h+m=39+(2+(2*h+((m+2)+6))) by omega,orbit_add,ySource,
        orbit_add,lowPrefix,hc,orbit_add,(normalize h b).1,orbit_add,lo]

private def w (n : Nat) := 1348990799076064768430+7002815304416790989376*((modulus/32768)*n)

theorem physical (n : Nat) : Transfer (apJ n) → Transfer (apA n) := by
  intro src conv
  change Transfer (j.at (4*r n)) at src
  change Converges (X (a.at (4*r n))) at conv
  change Converges (Y (a.at (4*r n)))
  have hx := (converges_shift (X (a.at (4*r n))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*r n))) 56).mpr
    (src ((converges_shift (X (j.at (4*r n))) 6).mp hx))
  have hit := reverseMeet 1 (r n) (b n) 5 (u n) (w n) (centerForm n)
    (by decide) (by unfold u; omega) (by unfold b u; omega)
    (by unfold u w; omega) (by unfold w; omega)
  change orbit (Y (a.at (4*r n))) 67=orbit (Y (j.at (4*r n))) 56 at hit
  rw [←hit] at hy
  exact (converges_shift (Y (a.at (4*r n))) 67).mp hy

private theorem apAForm (n : Nat) :
    apA n=A0+modulus*(29548117155177824256*n) := by
  unfold apA r R370Y58Height.a Prog.at A0
  simp only [Nat.mul_add]
  rw [show 7387029288794456064*(4*6274)=185384887031585669382144 by decide, ←Nat.add_assoc,
    show 1131099875562376657917+185384887031585669382144=186515986907148046040061 by decide]
  congr 1
  calc
    7387029288794456064*(4*(modulus*n)) = modulus*((4*7387029288794456064)*n) := by ac_rfl
    _ = _ := by rw [show (4:Nat)*7387029288794456064=29548117155177824256 by decide]

private theorem apJForm (n : Nat) :
    apJ n=J0+modulus*(3505953353861431296*n) := by
  unfold apJ r R370Y58Height.j Prog.at J0
  simp only [Nat.mul_add]
  rw [show 876488338465357824*(4*6274)=21996351342126619951104 by decide, ←Nat.add_assoc,
    show 134207651250809339781+21996351342126619951104=22130558993377429290885 by decide]
  congr 1
  calc
    876488338465357824*(4*(modulus*n)) = modulus*((4*876488338465357824)*n) := by ac_rfl
    _ = _ := by rw [show (4:Nat)*876488338465357824=3505953353861431296 by decide]

private theorem apMod (x x0 t D : Nat) (eq : x=x0+modulus*t) (hd : D ∣ modulus) :
    x%D=x0%D := by
  obtain ⟨k,hk⟩ := hd
  rw [eq,hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem distinct (n k z : Nat) (g : R370Y58Complement.Guard k (r n) z)
    (hz : z%4=2) : z=30 := by
  have g0 : R370Y58Complement.Guard 1 (r n) 30 := ⟨b n,centerForm n,residue n⟩
  have H := R370Y58Complement.heightUnique 1 (r n) 30 k z g0 g (by decide) hz
  subst k
  obtain ⟨c,ec,pc⟩ := g
  have same := Nat.eq_of_mul_eq_mul_left (by decide : 0<4^1) ((centerForm n).symm.trans ec)
  have E := residue n
  rw [same,pc] at E
  exact E

private theorem reduceMod (h r M z : Nat) (div : 64 ∣ M)
    (g : ∃ b, center r=4^h*b ∧ (3^h*b)%M=z) :
    R370Y58Complement.Guard h r (z%64) := by
  obtain ⟨b,eq,p⟩ := g
  refine ⟨b,eq,?_⟩
  have H := congrArg (fun x : Nat => x%64) p
  change (3^h*b%M)%64=z%64 at H
  rwa [Nat.mod_mod_of_dvd _ div] at H

private theorem parameter {n s : Nat} (eq : apA n=a.at (4*s)) : s=r n := by
  change a.at (4*r n)=a.at (4*s) at eq
  dsimp only [a,Prog.at] at eq
  omega

private theorem before7046 (n : Nat) : LiveNow (apA n) ∧ ¬R370Y58_7046.Updated (apA n) := by
  have old := R370Y58HeightJob106.originFresh (4*r n)
  refine ⟨old.1,?_⟩
  intro hit
  rcases hit with ((((((((p|row)|zero)|height)|gap)|comp)|six)|ret)|last)
  · exact old.2 p
  · obtain ⟨v,E⟩ := row
    dsimp [apA,a,R370Y58.a,Prog.at] at E
    omega
  · obtain ⟨v,E⟩ := zero
    have H : r n=64*v := by dsimp [apA,r,a,R370Y58232.a,Prog.at] at E ⊢; omega
    have F := centerForm n
    rw [H] at F
    unfold center at F
    omega
  · obtain ⟨k,s,_,g,eq⟩ := height
    have H := parameter eq
    subst s
    have E := distinct n k 2 g (by decide)
    contradiction
  · have H := R370Y58ComplementRebase.supportResidue (apA n) gap.1
    change a.at (4*r n)%262144=29693 at H
    rw [R370Y58HeightJob106.originResidue] at H
    contradiction
  · obtain ⟨k,s,z,_,hz,g,eq⟩ := comp
    have H := parameter eq
    subst s
    have zmod : z%4=2 := by unfold R370Y58Complement.Terminal at hz; omega
    have E := distinct n k z g zmod
    unfold R370Y58Complement.Terminal at hz
    omega
  · obtain ⟨k,s,_,g,eq⟩ := six
    have H := parameter eq
    subst s
    have E := distinct n k 6 (R370Y58Residue6.guard64 k (r n) g) (by decide)
    contradiction
  · obtain ⟨k,l,s,z,_,_,g,eq⟩ := ret
    have H := parameter eq
    subst s
    have E := distinct n k 6
      (R370Y58Return1414.guard64 k (r n) (R370Y58Return1414.outerGuard k l (r n) z g)) (by decide)
    contradiction
  · obtain ⟨k,s,_,g,eq⟩ := last
    have H := parameter eq
    subst s
    have E := distinct n k 6
      (R370Y58_7046.guard64 k (r n) (R370Y58_7046.outerGuard k (r n) g)) (by decide)
    contradiction

private theorem late (i : Nat) (ready : LiveNow i ∧ ¬R370Y58_7046.Updated i)
    (phase : i%2048=1021 ∨ i%2048=1925)
    (mod18 : i%262144≠29693) : LiveNow i ∧ ¬R370232Direct33Active.Updated i := by
  have noO (v : Nat) (E : i=NexoPhase1021Gap15Direct.O.at v) : False := by
    apply mod18
    rw [E]
    dsimp [NexoPhase1021Gap15Direct.O,Prog.at]; omega
  have no94 (v : Nat) (E : i=NexoAnchor7H94.O94.at v) : False := by
    apply mod18
    rw [E]
    dsimp [NexoAnchor7H94.O94,Prog.at]; omega
  have rat (e : ShadowBurdaRational13.Row) (mem : e∈ShadowBurdaRational13.entries)
      (v : Nat) (E : i=e.root.at v) : False := by
    have cert : ShadowBurdaRational13.entries.all (fun e => decide
        (e.root.a%2048≠1021 ∧ e.root.a%2048≠1925 ∧ e.root.d%2048=0))=true :=
      by decide +kernel
    have H := of_decide_eq_true (List.all_eq_true.mp cert e mem)
    have m : (e.root.at v)%2048=e.root.a%2048 := by
      unfold Prog.at
      rw [Nat.add_mod,Nat.mul_mod,H.2.2,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
    rw [E,m] at phase
    exact phase.elim H.1 H.2.1
  refine ⟨ready.1,?_⟩
  rintro ((((((old|⟨v,E⟩)|⟨v,_,E,_,_⟩)|⟨v,_,E,_,_⟩)|
    low|high)|q5)|⟨v,E⟩)
  · exact ready.2 old
  · exact no94 v E
  · exact noO v E
  · exact noO v E
  · obtain ⟨_,_,e,mem,v,_,_,_,E,_,_,_,_,_⟩ := low
    exact rat e mem v E
  · obtain ⟨⟨_,_,v,_,_,E,_,_⟩,_,_⟩ := high
    rw [E] at phase
    dsimp [ShadowBurdaRational13Strict.row127,Prog.at] at phase
    omega
  · obtain ⟨e,mem,v,_,_,_,E,_,_,_,_,_⟩ := q5
    exact rat e mem v E
  · rw [E] at phase
    dsimp [NexoR370232Direct33.O,Prog.at] at phase
    omega

private theorem scaleA (n : Nat) : LiveNow (apA n) ∧ ¬R370Scale2RouterActive.Updated (apA n) := by
  have prior := late (apA n) (before7046 n) (.inl (aPhase _)) (by
    change a.at (4*r n)%262144≠29693
    rw [R370Y58HeightJob106.originResidue]; decide)
  refine ⟨prior.1,?_⟩
  rintro (old|⟨p,hp,r',_,_,v,eq⟩)
  · exact prior.2 old
  · have table : NexoR370Scale2Router.routes.all (fun p => decide
      ((A0/27)%p.d≠p.a%p.d ∧ 1048576%p.d=0))=true := by decide +kernel
    have T := of_decide_eq_true (List.all_eq_true.mp table p hp)
    have div : p.d ∣ modulus := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero T.2) (by decide +kernel)
    have H := congrArg (fun x : Nat => x/27%p.d) eq
    change apA n/27%p.d=(27*(p.a+p.d*r')+27*p.d*27*v)/27%p.d at H
    have left : apA n/27=A0/27+modulus*(1094374709451030528*n) := by
      rw [apAForm,show 29548117155177824256=27*1094374709451030528 by decide]
      have E : modulus*((27*1094374709451030528)*n)=27*(modulus*(1094374709451030528*n)) := by ac_rfl
      rw [E,Nat.add_mul_div_left _ _ (by decide : 0<27)]
    have right : 27*(p.a+p.d*r')+27*p.d*27*v=27*(p.a+p.d*(r'+27*v)) := by
      simp only [Nat.mul_add]; ac_rfl
    have C := apMod (A0/27+modulus*(1094374709451030528*n))
      (A0/27) (1094374709451030528*n) p.d rfl div
    rw [left,C,right,Nat.mul_comm 27,
      Nat.mul_div_cancel _ (by decide : 0<27),Nat.add_mul_mod_self_left] at H
    exact T.1 H

private theorem scaleJ (n : Nat) : LiveNow (apJ n) ∧ ¬R370Scale2RouterActive.Updated (apJ n) := by
  have prior := late (apJ n) (R370Y58_7046.sourceRetained _) (.inr (jPhase _)) (by
    rw [apMod _ _ _ _ (apJForm n) (by decide +kernel : 262144 ∣ modulus)]; decide)
  refine ⟨prior.1,?_⟩
  rintro (old|⟨p,_,r',_,_,v,eq⟩)
  · exact prior.2 old
  · have H := congrArg (fun x : Nat => x%27) eq
    change apJ n%27=((NexoR370Scale2Router.O p r').at v)%27 at H
    rw [apMod _ _ _ _ (apJForm n) (by decide +kernel : 27 ∣ modulus)] at H
    simp [J0,NexoR370Scale2Router.O,Prog.at,Nat.add_mod,Nat.mul_mod] at H

private theorem middleNo (n : Nat) (res : (4*n+3)%9≠0) :
    ¬R370MidHeightRouterActive.Cut n := by
  rintro ⟨p,g,v,eq⟩
  have r : 7≤p.r := g.1
  let B := 3^(p.r+1)
  have d9 : 9 ∣ B := by
    refine ⟨3^(p.r-1),?_⟩
    dsimp [B]
    rw [show p.r+1=2+(p.r-1) by omega,Nat.pow_add]
  have tr : (B*p.u)%8=7 := by
    have H := g.2.2.2.2.2.2.1
    change (B*p.u-3)%8=4 at H
    omega
  have E : 4*n+3=B*(p.u+216*p.a)+4*(54*B*2^p.b)*v := by
    have H : (B*(p.u+216*p.a))%8=7 := by
      rw [Nat.mul_add,Nat.add_mod,
        show B*(216*p.a)=(B*p.a)*8*27 by
          rw [show (216:Nat)=8*27 by decide]; ac_rfl,
        show (B*p.a)*8*27=((B*p.a)*27)*8 by ac_rfl,
        Nat.mul_mod_left,Nat.add_zero,Nat.mod_mod]
      exact tr
    have Q := Nat.div_add_mod (B*(p.u+216*p.a)) 4
    have Q' := Nat.div_add_mod (B*(p.u+216*p.a)-3) 4
    have mod4 : (B*(p.u+216*p.a)-3)%4=0 := by omega
    change n=(B*(p.u+216*p.a)-3)/4+(54*B*2^p.b)*v at eq
    rw [mod4] at Q'
    rw [eq,Nat.mul_add,show 4*((54*B*2^p.b)*v)=4*(54*B*2^p.b)*v by ac_rfl]
    omega
  apply res
  apply Nat.mod_eq_zero_of_dvd
  rw [E]
  apply Nat.dvd_add
  · exact Nat.dvd_mul_right_of_dvd d9 _
  · have H : 4*(54*B*2^p.b)*v=B*(4*54*2^p.b*v) := by ac_rfl
    rw [H]
    exact Nat.dvd_mul_right_of_dvd d9 _


private def noXOdd (n : Nat) : Bool :=
  (List.range 6).all (fun q => (List.range 6).all (fun m => (List.range 266).all (fun c =>
    let k := (2^m*n-c)/3^q
    if 1≤q ∧ 1≤m ∧ 2^m<3^q ∧ 0<c ∧ c%2=1 ∧ c≤2^m*n ∧ (2^m*n-c)%3^q=0
    then decide (Pruned370.orbit (3*n+2) 4 % 2^80 ≠
      Pruned370.orbit (3*k+2) (4+m) % 2^80)
    else true)))

private theorem xMod (t x x0 d : Nat) (ht : t≤9) (eq : x=x0+2^155*d) :
    Pruned370.orbit (3*x+2) t%2^80=Pruned370.orbit (3*x0+2) t%2^80 := by
  apply orbitMod
  have E : 3*x+2=(3*x0+2)+2^155*(3*d) := by
    rw [eq,Nat.mul_add,show 3*(2^155*d)=2^155*(3*d) by ac_rfl]
    omega
  have H : 2^t*2^80 ∣ 2^155 := by
    refine ⟨2^(155-(t+80)),?_⟩
    rw [←Nat.pow_add,←Nat.pow_add,show t+80+(155-(t+80))=155 by omega]
  obtain ⟨e,he⟩ := H
  rw [E,he,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem oddNo (n n0 v : Nat) (base : 265≤n0)
    (form : n=n0+modulus*v) (check : noXOdd n0=true) :
    ¬ R370OddTernaryInverseActive.Cut n := by
  rintro ⟨p,⟨g,leaf,hx,hy⟩,w,E⟩
  let k := (NexoOddTernaryInverseRouter.K p).at w
  have S := NexoOddTernaryNoCut.sourceEq p w g
  rw [←E] at S
  change 3^p.q*k+p.c=2^p.m*n at S
  have X := meet_sound (xp (NexoOddTernaryInverseRouter.O p)) 4
    (xp (NexoOddTernaryInverseRouter.K p)) (4+p.m) hx w
  rw [xp_at,xp_at,←E] at X
  obtain ⟨ha,hlt,ho,hb,hb',hq,hq',hm,hm',rat,hc,hc',hco,hsmall,div,hy'⟩ := g
  have cp : p.c≤2^p.m*n0 := by
    have H := Nat.mul_le_mul_right n0 (Nat.one_le_pow p.m 2 (by decide))
    omega
  let b0 := 2^p.m*n0-p.c
  let k0 := b0/3^p.q
  let d := 2^p.m*(3^(134-p.q)*v)
  have f : modulus=3^p.q*(2^155*3^(134-p.q)) := by
    unfold modulus
    have H : (3:Nat)^134=3^p.q*3^(134-p.q) := by
      rw [←Nat.pow_add,show p.q+(134-p.q)=134 by omega]
    rw [H]
    ac_rfl
  have W : 3^p.q*k=b0+3^p.q*(2^155*d) := by
    apply Nat.add_right_cancel (m:=p.c)
    calc
      3^p.q*k+p.c = 2^p.m*n := S
      _ = 2^p.m*n0+3^p.q*(2^155*d) := by
        rw [form,Nat.mul_add]
        congr 1
        rw [f]
        dsimp only [d]
        ac_rfl
      _ = (b0+3^p.q*(2^155*d))+p.c := by
        have F : b0+p.c=2^p.m*n0 := Nat.sub_add_cancel cp
        rw [←F]
        ac_rfl
  have div0 : b0%3^p.q=0 := by
    have H := congrArg (fun x : Nat => x%3^p.q) W
    change (3^p.q*k)%3^p.q=(b0+3^p.q*(2^155*d))%3^p.q at H
    rw [Nat.mul_mod_right,Nat.add_mul_mod_self_left] at H
    exact H.symm
  have K : k=k0+2^155*d := by
    have H := congrArg (fun x : Nat => x/3^p.q) W
    change (3^p.q*k)/3^p.q=(b0+3^p.q*(2^155*d))/3^p.q at H
    have pos : 0<3^p.q := Nat.pow_pos (by decide)
    rw [Nat.mul_comm (3^p.q) k,Nat.mul_div_cancel _ pos,Nat.add_mul_div_left _ _ pos] at H
    exact H
  have no := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check p.q
    (List.mem_range.mpr (by omega))) p.m (List.mem_range.mpr (by omega))) p.c
    (List.mem_range.mpr (by omega))
  change (if 1≤p.q ∧ 1≤p.m ∧ 2^p.m<3^p.q ∧ 0<p.c ∧ p.c%2=1 ∧
    p.c≤2^p.m*n0 ∧ b0%3^p.q=0 then
    decide (Pruned370.orbit (3*n0+2) 4%2^80 ≠ Pruned370.orbit (3*k0+2) (4+p.m)%2^80)
    else true)=true at no
  rw [if_pos ⟨hq,hm,rat,hc,hco,cp,div0⟩] at no
  have no' := of_decide_eq_true no
  have XX := congrArg (fun x : Nat => x%2^80) X
  change TerrasClock.orbit (3*n+2) 4%2^80=TerrasClock.orbit (3*k+2) (4+p.m)%2^80 at XX
  rw [←R370OrbitAdapter.orbit_eq,←R370OrbitAdapter.orbit_eq] at XX
  have N : n=n0+2^155*(3^134*v) := by rw [form]; unfold modulus; ac_rfl
  rw [xMod 4 n n0 _ (by decide) N,xMod (4+p.m) k k0 _ (by omega) K] at XX
  exact no' XX

private theorem oddA (n : Nat) : ¬R370OddTernaryInverseActive.Cut (apA n) :=
  oddNo _ _ _ (by decide) (apAForm n) (by decide +kernel)

private theorem oddJ (n : Nat) : ¬R370OddTernaryInverseActive.Cut (apJ n) :=
  oddNo _ _ _ (by decide) (apJForm n) (by decide +kernel)

private theorem midTransport (x x0 v : Nat) (eq : x=x0+modulus*v)
    (base : (4*x0+3)%9≠0) : ¬R370MidHeightRouterActive.Cut x := by
  apply middleNo
  have E : 4*x+3=(4*x0+3)+modulus*(4*v) := by rw [eq,Nat.mul_add]; ac_rfl
  rw [apMod _ _ _ _ E (by decide +kernel : 9 ∣ modulus)]
  exact base

private theorem reserveA0 : clearSeed A0 0=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveA1 : clearSeed A0 1=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveA2 : clearSeed A0 2=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveA3 : clearSeed A0 3=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveA4 : clearSeed A0 4=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveA5 : clearSeed A0 5=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveA6 : clearSeed A0 6=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveA7 : clearSeed A0 7=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem noReserveA (n : Nat) : ¬R370ReserveShiftedSeedActive.Cut (apA n) := by
  apply excludeCongruent (apA n) A0
  · exact apMod _ _ _ _ (apAForm n) (Nat.dvd_refl _)
  · intro u hu
    have disj : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by omega
    rcases disj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact reserveA0
    · exact reserveA1
    · exact reserveA2
    · exact reserveA3
    · exact reserveA4
    · exact reserveA5
    · exact reserveA6
    · exact reserveA7
private theorem reserveJ0 : clearSeed J0 0=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveJ1 : clearSeed J0 1=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveJ2 : clearSeed J0 2=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveJ3 : clearSeed J0 3=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveJ4 : clearSeed J0 4=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveJ5 : clearSeed J0 5=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveJ6 : clearSeed J0 6=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem reserveJ7 : clearSeed J0 7=true := by
  set_option maxHeartbeats 0 in decide +kernel
private theorem noReserveJ (n : Nat) : ¬R370ReserveShiftedSeedActive.Cut (apJ n) := by
  apply excludeCongruent (apJ n) J0
  · exact apMod _ _ _ _ (apJForm n) (Nat.dvd_refl _)
  · intro u hu
    have disj : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by omega
    rcases disj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact reserveJ0
    · exact reserveJ1
    · exact reserveJ2
    · exact reserveJ3
    · exact reserveJ4
    · exact reserveJ5
    · exact reserveJ6
    · exact reserveJ7

theorem originFresh (n : Nat) : LiveNow (apA n) ∧ ¬R370ReserveShiftedSeedActive.Updated (apA n) := by
  refine ⟨(scaleA n).1,?_⟩
  rintro (((old|odd)|mid)|res)
  · exact (scaleA n).2 old
  · exact oddA n odd
  · exact midTransport _ _ _ (apAForm n) (by decide) mid
  · exact noReserveA n res

theorem sourceRetained (n : Nat) : LiveNow (apJ n) ∧ ¬R370ReserveShiftedSeedActive.Updated (apJ n) := by
  refine ⟨(scaleJ n).1,?_⟩
  rintro (((old|odd)|mid)|res)
  · exact (scaleJ n).2 old
  · exact oddJ n odd
  · exact midTransport _ _ _ (apJForm n) (by decide) mid
  · exact noReserveJ n res

def Cut (i : Nat) : Prop := ∃ n, i=apA n
theorem separatePrevious (i : Nat) (hit : Cut i) : ¬R370Y58AP62.Cut i := by
  obtain ⟨n,rfl⟩ := hit
  rintro ⟨t,E⟩
  have H := parameter E
  change 386+modulus*t=r n at H
  have L := congrArg (fun x : Nat => x%512) H
  change (386+modulus*t)%512=(6274+modulus*n)%512 at L
  have mod : modulus%512=0 := by decide +kernel
  simp [Nat.add_mod,Nat.mul_mod,mod] at L

def Updated (i : Nat) : Prop := R370ReserveShiftedSeedActive.Updated i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem remaining_iff : R370ReserveShiftedSeedActive.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun H => outside (.inl H))
  · intro ext i live outside
    by_cases hit : Cut i
    · obtain ⟨n,rfl⟩ := hit
      have H := sourceRetained n
      apply physical n (ext _ H.1 ?_)
      rintro (old|⟨v,eq⟩)
      · exact H.2 old
      · have P := jPhase (4*r n)
        change j.at (4*r n)=a.at (4*r v) at eq
        rw [eq,aPhase] at P
        contradiction
    · exact ext i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370ReserveShiftedSeedActive.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬R370ReserveShiftedSeedActive.Updated i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · rintro ⟨n,rfl⟩
    have H := originFresh n
    exact ⟨H.1,H.2,.inr ⟨n,rfl⟩⟩

theorem witness :
    LiveNow A0 ∧ ¬R370ReserveShiftedSeedActive.Updated A0 ∧
      Updated A0 :=
  (exact_delta _).mpr ⟨0,by decide +kernel⟩

end R370Y58ReverseM5

namespace R370Y58ReverseM5Rebased
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted R370Y58Height
open R370Y58ReverseM5 (Cut apA apJ A0)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
abbrev Prior := R370Y58AP62.Updated
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem originFresh (n : Nat) : LiveNow (apA n) ∧ ¬Prior (apA n) := by
  have H := R370Y58ReverseM5.originFresh n
  exact ⟨H.1,fun p => p.elim H.2 (R370Y58ReverseM5.separatePrevious _ ⟨n,rfl⟩)⟩

theorem sourceRetained (n : Nat) : LiveNow (apJ n) ∧ ¬Updated (apJ n) := by
  have H := R370Y58ReverseM5.sourceRetained n
  refine ⟨H.1,?_⟩
  rintro ((old | ⟨v,eq⟩) | new)
  · exact H.2 old
  · have P := jPhase (4*R370Y58ReverseM5.r n)
    change j.at (4*R370Y58ReverseM5.r n)=a.at (4*R370Y58AP62.r v) at eq
    rw [eq,aPhase] at P
    contradiction
  · obtain ⟨v,eq⟩ := new
    have P := jPhase (4*R370Y58ReverseM5.r n)
    change j.at (4*R370Y58ReverseM5.r n)=a.at (4*R370Y58ReverseM5.r v) at eq
    rw [eq,aPhase] at P
    contradiction

theorem remaining_iff : R370Y58AP62.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun H => outside (.inl H))
  · intro ext i live outside
    by_cases hit : Cut i
    · obtain ⟨n,rfl⟩ := hit
      have H := sourceRetained n
      exact R370Y58ReverseM5.physical n (ext _ H.1 H.2)
    · exact ext i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370Y58AP62.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Cut i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · rintro ⟨n,rfl⟩
    have H := originFresh n
    exact ⟨H.1,H.2,.inr ⟨n,rfl⟩⟩

theorem witness :
    LiveNow A0 ∧ ¬Prior A0 ∧ Updated A0 :=
  (exact_delta _).mpr ⟨0,by decide +kernel⟩

end R370Y58ReverseM5Rebased
