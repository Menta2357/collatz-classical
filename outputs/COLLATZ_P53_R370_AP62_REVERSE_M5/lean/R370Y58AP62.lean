import R370ReserveXVetoAP62

namespace R370Y58AP62
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted R370Y58Height
open R370ReserveXVetoAP62 (modulus apA apJ orbitMod)
open TerrasClock (orbit)
set_option maxHeartbeats 500000
set_option maxRecDepth 65536

def r (n : Nat) := 386+modulus*n
private def b (n : Nat) := 47761606091152665034+57636339954047662464*((modulus/512)*n)
private def u (n : Nat) := 4477650571045562347+5403406870691968356*((modulus/512)*n)

private theorem rForm (n : Nat) : r n=386+512*((modulus/512)*n) := by
  unfold r
  rw [←Nat.mul_assoc,show 512*(modulus/512)=modulus by decide +kernel]

private theorem centerForm (n : Nat) : center (r n)=4*b n := by
  rw [rForm]
  unfold center b
  omega

private theorem residue (n : Nat) : (3*b n)%64=30 := by unfold b; omega

private theorem physical (n : Nat) : Transfer (apJ n) → Transfer (apA n) := by
  intro src conv
  change Transfer (j.at (4*r n)) at src
  change Converges (X (a.at (4*r n))) at conv
  change Converges (Y (a.at (4*r n)))
  have hx := (converges_shift (X (a.at (4*r n))) 17).mpr conv
  rw [xMeet] at hx
  have hy := (converges_shift (Y (j.at (4*r n))) 50).mpr
    (src ((converges_shift (X (j.at (4*r n))) 6).mp hx))
  have hit := R370Y58Terminal62.heightMeet 1 (r n) (b n) 5 (u n) (centerForm n)
    (by decide) (by unfold u; omega) (by unfold b u; omega) (by unfold u; omega)
  change orbit (Y (a.at (4*r n))) 61=orbit (Y (j.at (4*r n))) 50 at hit
  rw [←hit] at hy
  exact (converges_shift (Y (a.at (4*r n))) 61).mp hy

private theorem apAForm (n : Nat) :
    apA n=R370Y58Terminal62.A+modulus*(29548117155177824256*n) := by
  unfold apA R370Y58Height.a Prog.at R370Y58Terminal62.A
  simp only [Nat.mul_add]
  rw [show 7387029288794456064*(4*386)=11405573221898640162816 by decide, ←Nat.add_assoc,
    show 1131099875562376657917+11405573221898640162816=12536673097461016820733 by decide]
  congr 1
  calc
    7387029288794456064*(4*(modulus*n)) = modulus*((4*7387029288794456064)*n) := by ac_rfl
    _ = _ := by rw [show (4:Nat)*7387029288794456064=29548117155177824256 by decide]

private theorem apJForm (n : Nat) :
    apJ n=R370Y58Terminal62.J+modulus*(3505953353861431296*n) := by
  unfold apJ R370Y58Height.j Prog.at R370Y58Terminal62.J
  simp only [Nat.mul_add]
  rw [show 876488338465357824*(4*386)=1353297994590512480256 by decide, ←Nat.add_assoc,
    show 134207651250809339781+1353297994590512480256=1487505645841321820037 by decide]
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
      ((R370Y58Terminal62.A/27)%p.d≠p.a%p.d ∧ 1048576%p.d=0))=true := by decide +kernel
    have T := of_decide_eq_true (List.all_eq_true.mp table p hp)
    have div : p.d ∣ modulus := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero T.2) (by decide +kernel)
    have H := congrArg (fun x : Nat => x/27%p.d) eq
    change apA n/27%p.d=(27*(p.a+p.d*r')+27*p.d*27*v)/27%p.d at H
    have left : apA n/27=R370Y58Terminal62.A/27+modulus*(1094374709451030528*n) := by
      rw [apAForm,show 29548117155177824256=27*1094374709451030528 by decide]
      have E : modulus*((27*1094374709451030528)*n)=27*(modulus*(1094374709451030528*n)) := by ac_rfl
      rw [E,Nat.add_mul_div_left _ _ (by decide : 0<27)]
    have right : 27*(p.a+p.d*r')+27*p.d*27*v=27*(p.a+p.d*(r'+27*v)) := by
      simp only [Nat.mul_add]; ac_rfl
    have C := apMod (R370Y58Terminal62.A/27+modulus*(1094374709451030528*n))
      (R370Y58Terminal62.A/27) (1094374709451030528*n) p.d rfl div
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
    simp [R370Y58Terminal62.J,NexoR370Scale2Router.O,Prog.at,Nat.add_mod,Nat.mul_mod] at H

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

theorem originFresh (n : Nat) : LiveNow (apA n) ∧ ¬R370ReserveShiftedSeedActive.Updated (apA n) := by
  refine ⟨(scaleA n).1,?_⟩
  rintro (((old|odd)|mid)|res)
  · exact (scaleA n).2 old
  · exact oddA n odd
  · exact midTransport _ _ _ (apAForm n) (by decide) mid
  · exact R370ReserveXVetoAP62.noCutAPA n res

theorem sourceRetained (n : Nat) : LiveNow (apJ n) ∧ ¬R370ReserveShiftedSeedActive.Updated (apJ n) := by
  refine ⟨(scaleJ n).1,?_⟩
  rintro (((old|odd)|mid)|res)
  · exact (scaleJ n).2 old
  · exact oddJ n odd
  · exact midTransport _ _ _ (apJForm n) (by decide) mid
  · exact R370ReserveXVetoAP62.noCutAPJ n res

def Cut (i : Nat) : Prop := ∃ n, i=apA n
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
    LiveNow R370Y58Terminal62.A ∧ ¬R370ReserveShiftedSeedActive.Updated R370Y58Terminal62.A ∧
      Updated R370Y58Terminal62.A :=
  (exact_delta _).mpr ⟨0,by decide +kernel⟩

end R370Y58AP62
