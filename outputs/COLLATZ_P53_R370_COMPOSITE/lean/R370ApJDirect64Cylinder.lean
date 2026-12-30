import R370ReverseM5ApJDirect64

namespace R370ApJDirect64Cylinder
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted R370Y58Height
open R370ReserveXVetoAP62 (modulus orbitMod clearSeed excludeCongruent)
open R370Y58ReverseM5 (apJ J0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

-- The congruence arguments are inherited from the Reverse M5 source audit.
private theorem apMod (x x0 t D : Nat) (eq : x=x0+modulus*t) (hd : D ∣ modulus) :
    x%D=x0%D := by
  obtain ⟨k,hk⟩ := hd
  rw [eq,hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]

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

private theorem midTransport (x x0 v : Nat) (eq : x=x0+modulus*v)
    (base : (4*x0+3)%9≠0) : ¬R370MidHeightRouterActive.Cut x := by
  apply middleNo
  have E : 4*x+3=(4*x0+3)+modulus*(4*v) := by rw [eq,Nat.mul_add]; ac_rfl
  rw [apMod _ _ _ _ E (by decide +kernel : 9 ∣ modulus)]
  exact base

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
def B (v : Nat) := J0+modulus*v
def L : Nat := 3505953353861431296

theorem Bsource (v : Nat) : B v=j.at (25096+2^116*3^121*v) := by
  unfold B J0 R370Y58Height.j Prog.at
  simp only [Nat.mul_add]
  rw [←Nat.add_assoc]
  have C : modulus=876488338465357824*(2^116*3^121) := by decide +kernel
  rw [←Nat.mul_assoc 876488338465357824,←C]

private theorem Bphase (v : Nat) : B v%2048=1925 := by
  rw [Bsource]
  exact jPhase _

private theorem scaleB (v : Nat) : LiveNow (B v) ∧ ¬R370Scale2RouterActive.Updated (B v) := by
  have source : LiveNow (B v) ∧ ¬R370Y58_7046.Updated (B v) := by
    rw [Bsource]
    exact R370Y58_7046.sourceRetained _
  have prior := late (B v) source (.inr (Bphase v)) (by
    rw [apMod _ _ _ _ (show B v=J0+modulus*v from rfl) (by decide +kernel : 262144 ∣ modulus)]
    decide)
  refine ⟨prior.1,?_⟩
  rintro (old|⟨p,_,r',_,_,u,eq⟩)
  · exact prior.2 old
  · have H := congrArg (fun x : Nat => x%27) eq
    change B v%27=((NexoR370Scale2Router.O p r').at u)%27 at H
    rw [apMod _ _ _ _ (show B v=J0+modulus*v from rfl) (by decide +kernel : 27 ∣ modulus)] at H
    simp [J0,NexoR370Scale2Router.O,Prog.at,Nat.add_mod,Nat.mul_mod] at H

private theorem noReserveB (v : Nat) : ¬R370ReserveShiftedSeedActive.Cut (B v) := by
  apply excludeCongruent (B v) J0
  · exact apMod _ _ _ _ (show B v=J0+modulus*v from rfl) (Nat.dvd_refl _)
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

theorem Bprior (v : Nat) : LiveNow (B v) ∧ ¬R370Y58ReverseM5Rebased.Updated (B v) := by
  refine ⟨(scaleB v).1,?_⟩
  have H : ¬R370ReserveShiftedSeedActive.Updated (B v) := by
    rintro (((old|odd)|mid)|res)
    · exact (scaleB v).2 old
    · exact oddNo _ _ _ (by decide : 265≤J0) (show B v=J0+modulus*v from rfl) (by decide +kernel) odd
    · exact midTransport _ _ _ (show B v=J0+modulus*v from rfl) (by decide) mid
    · exact noReserveB v res
  rintro ((old | ⟨u,eq⟩) | ⟨u,eq⟩)
  · exact H old
  · have P := Bphase v
    change B v=a.at (4*R370Y58AP62.r u) at eq
    rw [eq,aPhase] at P
    contradiction
  · have P := Bphase v
    change B v=a.at (4*R370Y58ReverseM5.r u) at eq
    rw [eq,aPhase] at P
    contradiction

abbrev Prior := R370ReverseM5ApJDirect64.Updated

theorem priorOnB (v : Nat) : Prior (B v) ↔ L ∣ v := by
  have cancel (t : Nat) : B v=apJ t ↔ v=L*t := by
    rw [R370ReverseM5ApJDirect64.apJForm]
    change J0+modulus*v=J0+modulus*(L*t) ↔ _
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (by decide : 0<modulus) (Nat.add_left_cancel h),
      fun h => congrArg (fun n => J0+modulus*n) h⟩
  constructor
  · rintro (old | ⟨t,eq⟩)
    · exact ((Bprior v).2 old).elim
    · exact ⟨t,(cancel t).mp eq⟩
  · rintro ⟨t,eq⟩
    exact .inr ⟨t,(cancel t).mpr eq⟩

def Cut (i : Nat) : Prop := i%2^64=12912848999676903301
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated

theorem Bcylinder (v : Nat) :
    B v=R370ReverseM5ApJDirect64.cylinder.at (1199+2^91*3^134*v) := by
  unfold B J0 R370ReverseM5ApJDirect64.cylinder Prog.at
  rw [Nat.mul_add,←Nat.add_assoc]
  have C : modulus=2^64*(2^91*3^134) := by decide +kernel
  rw [←Nat.mul_assoc (2^64),←C]
  rfl

theorem cutB (v : Nat) : Cut (B v) := by
  rw [Bcylinder]
  unfold Cut R370ReverseM5ApJDirect64.cylinder Prog.at
  rw [Nat.add_mul_mod_self_left]
  decide

theorem cutTransfer (i : Nat) (hit : Cut i) : Transfer i := by
  have E := Nat.mod_add_div i (2^64)
  change i%2^64=12912848999676903301 at hit
  rw [hit] at E
  have H := R370ReverseM5ApJDirect64.cylinderTransfer (i/2^64)
  change Transfer (12912848999676903301+2^64*(i/2^64)) at H
  rwa [E] at H

theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := .inl old

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ (LiveNow i ∧ ¬Prior i ∧ Cut i) := by
  constructor
  · rintro ⟨live,outside,old|hit⟩
    · exact (outside old).elim
    · exact ⟨live,outside,hit⟩
  · exact fun ⟨live,outside,hit⟩ => ⟨live,outside,.inr hit⟩

theorem exactOnB (v : Nat) : (LiveNow (B v) ∧ ¬Prior (B v) ∧ Updated (B v)) ↔ ¬L ∣ v := by
  rw [exact_delta,priorOnB]
  exact ⟨fun h => h.2.1,fun h => ⟨(Bprior v).1,h,cutB v⟩⟩

theorem remaining_iff : R370ReverseM5ApJDirect64.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun old => outside (.inl old))
  · intro rem i live outside
    by_cases hit : Cut i
    · exact cutTransfer i hit
    · exact rem i live (fun H => H.elim outside hit)

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370ReverseM5ApJDirect64.convergence_iff_remaining.trans remaining_iff

theorem witness : LiveNow (B 1) ∧ ¬Prior (B 1) ∧ Updated (B 1) :=
  (exactOnB 1).mpr (by decide)

end R370ApJDirect64Cylinder
