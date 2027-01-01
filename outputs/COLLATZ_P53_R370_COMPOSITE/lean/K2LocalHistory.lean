import R370O2Band85
namespace K2LocalHistory
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted R370Y58Height
open R370ReserveXVetoAP62 (orbitMod)
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def modulus : Nat := 2^39*3^13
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


def noXOdd (n : Nat) : Bool :=
  (List.range 6).all (fun q => (List.range 6).all (fun m => (List.range 266).all (fun c =>
    let k := (2^m*n-c)/3^q
    if 1≤q ∧ 1≤m ∧ 2^m<3^q ∧ 0<c ∧ c%2=1 ∧ c≤2^m*n ∧ (2^m*n-c)%3^q=0
    then decide (Pruned370.orbit (3*n+2) 4 % 2^8 ≠
      Pruned370.orbit (3*k+2) (4+m) % 2^8)
    else true)))


private theorem xMod (t x x0 d : Nat) (ht : t≤9) (eq : x=x0+2^39*d) :
    Pruned370.orbit (3*x+2) t%2^8=Pruned370.orbit (3*x0+2) t%2^8 := by
  apply orbitMod
  have E : 3*x+2=(3*x0+2)+2^39*(3*d) := by
    rw [eq,Nat.mul_add,show 3*(2^39*d)=2^39*(3*d) by ac_rfl]
    omega
  have H : 2^t*2^8 ∣ 2^39 := by
    refine ⟨2^(39-(t+8)),?_⟩
    rw [←Nat.pow_add,←Nat.pow_add,show t+8+(39-(t+8))=39 by omega]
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
  let d := 2^p.m*(3^(13-p.q)*v)
  have f : modulus=3^p.q*(2^39*3^(13-p.q)) := by
    unfold modulus
    have H : (3:Nat)^13=3^p.q*3^(13-p.q) := by
      rw [←Nat.pow_add,show p.q+(13-p.q)=13 by omega]
    rw [H]
    ac_rfl
  have W : 3^p.q*k=b0+3^p.q*(2^39*d) := by
    apply Nat.add_right_cancel (m:=p.c)
    calc
      3^p.q*k+p.c = 2^p.m*n := S
      _ = 2^p.m*n0+3^p.q*(2^39*d) := by
        rw [form,Nat.mul_add]
        congr 1
        rw [f]
        dsimp only [d]
        ac_rfl
      _ = (b0+3^p.q*(2^39*d))+p.c := by
        have F : b0+p.c=2^p.m*n0 := Nat.sub_add_cancel cp
        rw [←F]
        ac_rfl
  have div0 : b0%3^p.q=0 := by
    have H := congrArg (fun x : Nat => x%3^p.q) W
    change (3^p.q*k)%3^p.q=(b0+3^p.q*(2^39*d))%3^p.q at H
    rw [Nat.mul_mod_right,Nat.add_mul_mod_self_left] at H
    exact H.symm
  have K : k=k0+2^39*d := by
    have H := congrArg (fun x : Nat => x/3^p.q) W
    change (3^p.q*k)/3^p.q=(b0+3^p.q*(2^39*d))/3^p.q at H
    have pos : 0<3^p.q := Nat.pow_pos (by decide)
    rw [Nat.mul_comm (3^p.q) k,Nat.mul_div_cancel _ pos,Nat.add_mul_div_left _ _ pos] at H
    exact H
  have no := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check p.q
    (List.mem_range.mpr (by omega))) p.m (List.mem_range.mpr (by omega))) p.c
    (List.mem_range.mpr (by omega))
  change (if 1≤p.q ∧ 1≤p.m ∧ 2^p.m<3^p.q ∧ 0<p.c ∧ p.c%2=1 ∧
    p.c≤2^p.m*n0 ∧ b0%3^p.q=0 then
    decide (Pruned370.orbit (3*n0+2) 4%2^8 ≠ Pruned370.orbit (3*k0+2) (4+p.m)%2^8)
    else true)=true at no
  rw [if_pos ⟨hq,hm,rat,hc,hco,cp,div0⟩] at no
  have no' := of_decide_eq_true no
  have XX := congrArg (fun x : Nat => x%2^8) X
  change TerrasClock.orbit (3*n+2) 4%2^8=TerrasClock.orbit (3*k+2) (4+p.m)%2^8 at XX
  rw [←R370OrbitAdapter.orbit_eq,←R370OrbitAdapter.orbit_eq] at XX
  have N : n=n0+2^39*(3^13*v) := by rw [form]; unfold modulus; ac_rfl
  rw [xMod 4 n n0 _ (by decide) N,xMod (4+p.m) k k0 _ (by omega) K] at XX
  exact no' XX

def J (w : Nat) := 134207651250809339781 + 876488338465357824*w
theorem live (w : Nat) : LiveNow (J w) := (R370Y58_7046.sourceRetained w).1

theorem beforeReserve (w : Nat) : ¬R370MidHeightRouterActive.Updated (J w) := by
  have prior := late (J w) (R370Y58_7046.sourceRetained w) (.inr (jPhase w))
    (by unfold J; omega)
  rintro (((old|⟨p,_,r',_,_,u,eq⟩)|o)|m)
  · exact prior.2 old
  · have H := congrArg (fun x : Nat => x%27) eq
    change J w%27=((NexoR370Scale2Router.O p r').at u)%27 at H
    rw [show J w%27=12 by unfold J; omega] at H
    simp [NexoR370Scale2Router.O,Prog.at,Nat.add_mod,Nat.mul_mod] at H
  · exact oddNo _ 134207651250809339781 w (by decide) rfl (by decide +kernel) o
  · exact middleNo _ (by unfold J; omega) m

def veto (i : Nat) := R370ReserveShiftedSeedActive.Cut i ∨ R370ApJDirect64Cylinder.Cut i ∨
    R370Direct64SwapDelta.Cut i ∨ R370ShortDelta.Cut i

theorem history (w : Nat) : R370O2Band85.Updated (J w) ↔ veto (J w) := by
  have phase : J w%2048=1925 := jPhase w
  constructor
  · rintro ((((((((((old|r)|⟨u,eq⟩)|⟨u,eq⟩)|⟨u,eq⟩)|d)|swap)|short)|⟨u,eq⟩)|⟨u,eq⟩)|⟨u,eq⟩)
    · exact (beforeReserve w old).elim
    · exact .inl r
    · change J w=a.at (4*R370Y58AP62.r u) at eq
      rw [eq,aPhase] at phase; contradiction
    · change J w=a.at (4*R370Y58ReverseM5.r u) at eq
      rw [eq,aPhase] at phase; contradiction
    · right; left
      rw [eq,R370ReverseM5ApJDirect64.apJCylinder]
      unfold R370ApJDirect64Cylinder.Cut R370ReverseM5ApJDirect64.cylinder Prog.at
      rw [Nat.add_mul_mod_self_left]; decide
    · exact .inr (.inl d)
    · exact .inr (.inr (.inl swap))
    · exact .inr (.inr (.inr short))
    · rw [eq,(R370O2Row232.residues u).1] at phase; contradiction
    · rw [eq,(R370O2Bits86.residues u).1] at phase; contradiction
    · rw [eq,(R370O2Band85.residues u).1] at phase; contradiction
  · rintro (r|d|swap|short)
    · left; left; left; left; left; left; left; left; left; right; exact r
    · left; left; left; left; left; right; exact d
    · left; left; left; left; right; exact swap
    · left; left; left; right; exact short

theorem residual (w : Nat) :
    (LiveNow (J w) ∧ ¬R370O2Band85.Updated (J w)) ↔ ¬veto (J w) := by
  rw [history,and_iff_right (live w)]
end K2LocalHistory
