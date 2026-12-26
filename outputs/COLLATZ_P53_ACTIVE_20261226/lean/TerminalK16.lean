import ExpandedK16
namespace TerminalK16
open Phase85Unweighted CentralBridge K16Q64
open CollatzCharacterBridge.CoberturaInverted
open ExpandedK16 (BelowParent leaves)
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

-- Layer 0: only the previously compiled triple. No new terminal is in scope.
section Old
open K16ExpandedSymm
private theorem oldMid (w : Nat) : OuterGuard (5594+9216*w) := by
  have adj : ForwardQ64.AdjGuard (1180+1944*w) := by
    refine Or.inl ⟨590+972*w,by omega,0,591+972*w,?_,Or.inl ?_⟩
    all_goals simp only [Nat.pow_zero,Nat.one_mul]; omega
  have bef : ForwardQ64.Before37 (787+1296*w) := by
    refine Or.inr ⟨393+648*w,by omega,?_⟩
    rwa [show 3*(393+648*w)+1=1180+1944*w by omega]
  have lift : Lift37Q64.Guard (787+1296*w) := by
    refine ⟨0,786+1296*w,?_,Or.inl ?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · rwa [show 1+3^0*(786+1296*w)=787+1296*w by simp only [Nat.pow_zero,Nat.one_mul]; omega]
  have ex : Offset2Expanded.Guard (1574+2592*w) := by
    refine ⟨0,1573+2592*w,?_,Or.inl ⟨787+1296*w,?_,lift⟩⟩
    all_goals simp only [Nat.pow_zero,Nat.one_mul]; omega
  have st : StageGuard (2098+3456*w) := by
    refine ⟨0,2097+3456*w,?_,Or.inr ⟨524+864*w,?_,?_⟩⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · rwa [show 3*(524+864*w)+2=1574+2592*w by omega]
  have ev : EvenStageGuard (4196+6912*w) := by
    refine ⟨0,4195+6912*w,2098+3456*w,?_,?_,st⟩
    all_goals simp only [Nat.pow_zero,Nat.one_mul]; omega
  refine ⟨0,5593+9216*w,?_,Or.inr (Or.inl ⟨1398+2304*w,?_,?_⟩)⟩
  · simp only [Nat.pow_zero,Nat.one_mul]; omega
  · simp only [Nat.pow_zero,Nat.one_mul]; omega
  · rwa [show 3*(1398+2304*w)+2=4196+6912*w by omega]

theorem oldTriple (w : Nat) :
    Converges (27*(1243+2048*w)-1) → Converges (1243+2048*w) := by
  apply K16TripleSymm.triple _ (by omega)
  · refine ⟨0,11186+18432*w,?_,Or.inl (Or.inl ⟨0,11186+18432*w,?_,?_⟩)⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]
    · simp only [Nat.pow_zero,Nat.one_mul]
      unfold ReverseQ64.Terminal
      omega
  · rw [show (9*(1243+2048*w)+1)/2=5594+9216*w by omega]
    exact oldMid w
  · refine ⟨0,1864+3072*w,?_,Or.inl (Or.inl ⟨1,466+768*w,?_,?_⟩)⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul,Nat.pow_one]; omega
    · simp only [Nat.pow_one]
      unfold ReverseQ64.Terminal
      omega

theorem terminal (w : Nat) :
    Converges (3*(4*(1243+2048*w))-1) → Converges (4*(1243+2048*w)) := by
  let s := 1243+2048*w
  have h : 0<s := by unfold s; omega
  have l := shift_meet ⟨11,12⟩ 2 ⟨26,27⟩ 0 (by decide +kernel) (s-1)
  have r := shift_meet ⟨1,1⟩ 0 ⟨4,4⟩ 2 (by decide +kernel) (s-1)
  dsimp only [Prog.at] at l r
  rw [show 11+12*(s-1)=3*(4*s)-1 by omega,show 26+27*(s-1)=27*s-1 by omega] at l
  rw [show 1+1*(s-1)=s by omega,show 4+4*(s-1)=4*s by omega] at r
  exact fun a => r (oldTriple w (l a))
end Old

-- Layer 1: a single additional endpoint. Normalization consumes an explicit proof.
def EndGuard (q : Nat) := Lift37Q64.Guard q ∨ ∃ w, q=4*(1243+2048*w)
theorem endRule (q : Nat) (g : EndGuard q) : Converges (3*q-1) → Converges q := by
  rcases g with h|⟨w,rfl⟩
  · exact ShadowMacroSymm.liftRule _ h
  · exact terminal w

def NewGuard (p : Nat) := ∃ h m q : Nat, p=1+4^h*m ∧ 1+3^h*m=2*q ∧ EndGuard q
theorem evenEnd (q : Nat) (h : EndGuard q) :
    Converges (3*(2*q)-2) → Converges (2*q) := by
  by_cases hq : q=0
  · subst q; simp only [Nat.mul_zero,Nat.zero_sub]; exact fun a => a
  have l := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
  have r := shift_meet ⟨4,6⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (q-1)
  dsimp [Prog.at] at l r
  simp only [Nat.zero_add,Nat.one_mul] at l
  rw [show 2+3*(q-1)=3*q-1 by omega,show 4+6*(q-1)=3*(2*q)-2 by omega] at r
  exact fun a => l (endRule q h (r a))

theorem normalize (h m : Nat) (g : Converges (3*(1+3^h*m)-2) → Converges (1+3^h*m)) :
    Converges (1+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    rw [show 3*(1+m)-2=1+3*m by omega] at g
    exact g
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨1,12⟩ 2 ⟨1,9⟩ 0 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => l (step (r a))

theorem newRule (p : Nat) (g : NewGuard p) : Converges (3*p-2) → Converges p := by
  obtain ⟨h,m,q,rfl,e,hg⟩ := g
  rw [show 3*(1+4^h*m)-2=1+3*(4^h*m) by omega]
  apply normalize
  rw [e]
  exact evenEnd q hg

-- Layer 2: reuse the physical proofs with NewGuard only at the two bottom calls.
def StagePlus (p : Nat) : Prop :=
  ForwardQ64.Before37 p ∨ ∃ k, p=4*k+2 ∧ NewGuard (3*k+2)
def StageGuard (p : Nat) : Prop := ∃ h m, p=1+4^h*m ∧ StagePlus (1+3^h*m)
theorem stagePlus (p : Nat) (g : StagePlus p) : Converges (3*p-1) → Converges p := by
  rcases g with h|⟨k,rfl,h⟩
  · exact ShadowMacroSymm.before37 _ h
  · have l := shift_meet ⟨2,3⟩ 0 ⟨2,4⟩ 2 (by decide +kernel) k
    have r := shift_meet ⟨5,12⟩ 2 ⟨4,9⟩ 0 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 2+4*k=4*k+2 by omega,show 2+3*k=3*k+2 by omega] at l
    rw [show 4+9*k=3*(3*k+2)-2 by omega,show 5+12*k=3*(4*k+2)-1 by omega] at r
    exact fun a => l (newRule _ h (r a))
theorem stageNormalize (h m : Nat) (g : StagePlus (1+3^h*m)) :
    Converges (2+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    have H := stagePlus (1+m) g
    rw [show 3*(1+m)-1=2+3*m by omega] at H
    exact H
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => l (step (r a))
theorem stageRule (p : Nat) (g : StageGuard p) : Converges (3*p-1) → Converges p := by
  obtain ⟨h,m,rfl,hg⟩ := g
  rw [show 3*(1+4^h*m)-1=2+3*(4^h*m) by omega]
  exact stageNormalize h m hg

def EvenStageGuard (u : Nat) : Prop := ∃ h m q, u=1+4^h*m ∧ 1+3^h*m=2*q ∧ StageGuard q
theorem evenStageNormalize (h m q : Nat) (eq : 1+3^h*m=2*q) (g : StageGuard q) :
    Converges (1+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq ⊢
    have l := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
    dsimp [Prog.at] at l
    simp only [Nat.zero_add,Nat.one_mul] at l
    have hp : q>0 := by omega
    rw [show 2*q=1+m by omega] at l
    -- use direct even high arm 6q−2; represented with q−1, constant4.
    have r' := shift_meet ⟨4,6⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (q-1)
    -- output F(4+6(q−1))=2+3(q−1)=3q−1
    dsimp [Prog.at] at r'
    rw [show 2+3*(q-1)=3*q-1 by omega,show 4+6*(q-1)=1+3*m by omega] at r'
    exact fun a => l (stageRule q g (r' a))
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq ⊢
    have step := ih (3*m) eq 
    have l := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨1,12⟩ 2 ⟨1,9⟩ 0 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => l (step (r a))
theorem evenStageRule (u : Nat) (g : EvenStageGuard u) : Converges (3*u-2) → Converges u := by
  obtain ⟨h,m,q,rfl,e,g⟩ := g
  rw [show 3*(1+4^h*m)-2=1+3*(4^h*m) by omega]
  exact evenStageNormalize h m q e g


theorem offset4Even (q : Nat) (g : NewGuard q) : Converges (3*(2*q)-4) → Converges (2*q) := by
  by_cases hq : q=0
  · subst q; simp only [Nat.mul_zero, Nat.zero_sub]; exact fun a => a
  have l := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
  have r := shift_meet ⟨2,6⟩ 1 ⟨1,3⟩ 0 (by decide +kernel) (q-1)
  dsimp [Prog.at] at l r
  simp only [Nat.zero_add,Nat.one_mul] at l
  rw [show 1+3*(q-1)=3*q-2 by omega,show 2+6*(q-1)=3*(2*q)-4 by omega] at r
  exact fun a => l (newRule q g (r a))

def OuterPlus (p : Nat) : Prop :=
  ForwardQ64.Before37 p ∨ (∃ k, p=4*k+2 ∧ EvenStageGuard (3*k+2)) ∨
    (∃ k q, p=16*k+12 ∧ 9*k+8=2*q ∧ NewGuard q)
def OuterGuard (p : Nat) : Prop := ∃ h m, p=1+4^h*m ∧ OuterPlus (1+3^h*m)
theorem outerPlus (p : Nat) (g : OuterPlus p) : Converges (3*p-1) → Converges p := by
  rcases g with h|⟨k,rfl,h⟩|⟨k,q,rfl,e,h⟩
  · exact ShadowMacroSymm.before37 _ h
  · have l := shift_meet ⟨2,3⟩ 0 ⟨2,4⟩ 2 (by decide +kernel) k
    have r := shift_meet ⟨5,12⟩ 2 ⟨4,9⟩ 0 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 2+4*k=4*k+2 by omega,show 2+3*k=3*k+2 by omega] at l
    rw [show 4+9*k=3*(3*k+2)-2 by omega,show 5+12*k=3*(4*k+2)-1 by omega] at r
    exact fun a => l (evenStageRule _ h (r a))
  · have l := shift_meet ⟨8,9⟩ 0 ⟨12,16⟩ 4 (by decide +kernel) k
    have r := shift_meet ⟨35,48⟩ 4 ⟨20,27⟩ 0 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 12+16*k=16*k+12 by omega,show 8+9*k=2*q by omega] at l
    rw [show 20+27*k=3*(2*q)-4 by omega,show 35+48*k=3*(16*k+12)-1 by omega] at r
    exact fun a => l (offset4Even q h (r a))
theorem outerNormalize (h m : Nat) (g : OuterPlus (1+3^h*m)) :
    Converges (2+3*(4^h*m)) → Converges (1+4^h*m) := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at g ⊢
    have H := outerPlus (1+m) g
    rw [show 3*(1+m)-1=2+3*m by omega] at H
    exact H
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have step := ih (3*m) g
    have l := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^h*m)
    have r := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) (4^h*m)
    dsimp [Prog.at] at l r
    rw [show 4^h*(4*m)=4*(4^h*m) by ac_rfl]
    rw [show 3*(4*(4^h*m))=12*(4^h*m) by omega]
    have hn : 4^h*(3*m)=3*(4^h*m) := by ac_rfl
    rw [hn] at step
    rw [show 3*(3*(4^h*m))=9*(4^h*m) by omega] at step
    exact fun a => l (step (r a))
theorem outerRule (p : Nat) (g : OuterGuard p) : Converges (3*p-1) → Converges p := by
  obtain ⟨h,m,rfl,hg⟩ := g
  rw [show 3*(1+4^h*m)-1=2+3*(4^h*m) by omega]
  exact outerNormalize h m hg


theorem triple (m : Nat) (odd : m%2=1)
    (g1 : OuterGuard (9*m))
    (g2 : OuterGuard ((9*m+1)/2))
    (g3 : OuterGuard ((3*m+1)/2)) :
    Converges (27*m-1) → Converges m := by
  have H1 := outerRule (9*m) g1
  have H2 := outerRule ((9*m+1)/2) g2
  have H3 := outerRule ((3*m+1)/2) g3
  rw [show 3*(9*m)-1=27*m-1 by omega] at H1
  have f1 := shift_meet ⟨9,18⟩ 1 ⟨14,27⟩ 0 (by decide +kernel) (m/2)
  have f2 := shift_meet ⟨5,9⟩ 0 ⟨3,6⟩ 1 (by decide +kernel) (m/2)
  have f3 := shift_meet ⟨3,6⟩ 1 ⟨5,9⟩ 0 (by decide +kernel) (m/2)
  have f4 := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) (m/2)
  dsimp [Prog.at] at f1 f2 f3 f4
  rw [show 9+18*(m/2)=9*m by omega,show 14+27*(m/2)=3*((9*m+1)/2)-1 by omega] at f1
  rw [show 5+9*(m/2)=(9*m+1)/2 by omega,show 3+6*(m/2)=3*m by omega] at f2 f3
  rw [show (9*m+1)/2=3*((3*m+1)/2)-1 by omega] at f3
  rw [show 2+3*(m/2)=(3*m+1)/2 by omega,show 1+2*(m/2)=m by omega] at f4
  exact fun a => f4 (H3 (f3 (f2 (H2 (f1 (H1 a))))))

-- Layer 3: the two specified residues and their dyadic progressions.
def Seed (c : Nat) : Prop := c%16384=9943 ∨ c%16384=14237
def Domain (u h a b t : Nat) : Prop :=
  1 ≤ h ∧ 243*z.at u+86=2^(5+2*h)*b ∧
  3^(h+2)*b=1+2^(5+2*a)*t ∧ Seed (3^a*t)

private theorem oddmul {x y : Nat} (hx : x%2=1) (hy : y%2=1) : x*y%2=1 := by
  rw [Nat.mul_mod,hx,hy]
private theorem odd3 (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact oddmul ih (by decide)

-- Lift a linear congruence by one bit, preserving a nonnegative quotient.
private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩ := ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega,hv]
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]

private theorem line {A D r m x v : Nat} (e : A+D*x=r+m*v) (s : Nat) :
    A+D*(x+m*s)=r+m*(v+D*s) := by
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add m v, Nat.add_assoc]
  congr 1
  ac_rfl

private theorem stepIndex (h a : Nat) : 24+2*h+2*a=(5+2*h)+((5+2*a)+14) := by omega

theorem crt (h a c : Nat) (hh : 1 ≤ h) (hc : Seed c) :
    ∃ u₀ : Nat, ∀ w : Nat, ∃ b t : Nat,
      Domain (u₀+2^(24+2*h+2*a)*w) h a b t ∧ (3^a*t)%16384=c%16384 := by
  let d := 243*1350851717672992089
  let e := 3^(h+2)*d
  let f := 3^a*e
  let l := 2^(5+2*h)
  let m := 2^(5+2*a)
  have od : d%2=1 := by unfold d; decide +kernel
  have oe : e%2=1 := oddmul (odd3 _) od
  have of' : f%2=1 := oddmul (odd3 _) oe
  obtain ⟨x,b₀,E⟩ := solve (243*675426114275250496+86) d 0 (5+2*h) od
  obtain ⟨y,t₀,H⟩ := solve (3^(h+2)*b₀) e 1 (5+2*a) oe
  obtain ⟨v,k,K⟩ := solve (3^a*t₀) f c 14 of'
  refine ⟨x+l*(y+m*v),fun w => ?_⟩
  let j := v+16384*w
  let i := y+m*j
  have step : 2^(24+2*h+2*a)=l*(m*16384) := by
    rw [show 24+2*h+2*a=(5+2*h)+((5+2*a)+14) by exact stepIndex h a,Nat.pow_add,
      Nat.pow_add 2 (5+2*a)]
  have eu : x+l*(y+m*v)+2^(24+2*h+2*a)*w=x+l*i := by
    rw [step]
    dsimp only [i,j]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eu]
  have ek : 3^a*(t₀+e*j)=c+16384*(k+f*w) := by
    rw [Nat.mul_add,← Nat.mul_assoc (3^a) e j]
    exact line K w
  have er : (3^a*(t₀+e*j))%16384=c%16384 := by
    rw [ek,Nat.add_mod,Nat.mul_mod 16384, Nat.mod_self, Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  refine ⟨b₀+d*i,t₀+e*j,⟨hh,?_,?_,?_⟩,er⟩
  · have ee := line E i
    rw [Nat.zero_add] at ee
    dsimp only [z,Prog.at]
    rw [Nat.mul_add,← Nat.mul_assoc 243, Nat.add_right_comm]
    exact ee
  · rw [Nat.mul_add,← Nat.mul_assoc (3^(h+2)) d i]
    exact line H j
  · unfold Seed at hc ⊢
    rw [er]
    exact hc

-- Terminal witnesses for the two original, non-expanded Lift37 calls.

private theorem direct (p : Nat) (pos : 0<p) (ok : ReverseQ64.Terminal (p-1)) :
    EndGuard p := by
  refine Or.inl ⟨0,p-1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,Or.inl (Or.inl ?_)⟩
  exact ⟨0,p-1,by simp only [Nat.pow_zero,Nat.one_mul],
    by simpa only [Nat.pow_zero,Nat.one_mul] using ok⟩

theorem inner (c : Nat) (hc : Seed c) :
    EndGuard ((1+c)/2) ∧ EndGuard ((1+3*c)/2) := by
  rcases hc with h|h
  · have eq : c=9943+16384*(c/16384) := by omega
    refine ⟨Or.inr ⟨c/16384,by omega⟩,direct _ (by omega) ?_⟩
    exact Or.inl (by omega)
  · have eq : c=14237+16384*(c/16384) := by omega
    refine ⟨direct _ (by omega) ?_,Or.inr ⟨2+3*(c/16384),by omega⟩⟩
    exact Or.inr (Or.inl (by omega))

theorem expandedPair (a t : Nat) (hs : Seed (3^a*t)) :
    NewGuard (1+4^a*t) ∧ NewGuard (1+4^a*(3*t)) := by
  obtain ⟨hl,hr⟩ := inner _ hs
  have par : (3^a*t)%2=1 := by unfold Seed at hs; omega
  constructor
  · exact ⟨a,t,(1+3^a*t)/2,rfl,by omega,hl⟩
  · refine ⟨a,3*t,(1+3*(3^a*t))/2,rfl,?_,hr⟩
    rw [show 3^a*(3*t)=3*(3^a*t) by ac_rfl]
    omega

def G3 (p : Nat) : Prop := ∃ k h b q v j : Nat,
  p=4*k+2 ∧ 3*k+2=1+4^h*b ∧ 1+3^h*b=2*q ∧
  q=1+4*v ∧ 1+3*v=4*j+2 ∧ NewGuard (3*j+2)
def G2 (p : Nat) : Prop := ∃ l b k r : Nat,
  p=1+4^l*b ∧ 1+3^l*b=16*k+12 ∧ 9*k+8=2*r ∧ NewGuard r

private theorem outer (h a b t m : Nat)
    (em : 9*m=1+8*(4^h*b))
    (et : 9*(3^h*b)=1+32*(4^a*t))
    (hs : Seed (3^a*t)) :
    ForwardQ64.MinusGuard (9*m) ∧ G2 ((9*m+1)/2) ∧ G3 ((3*m+1)/2) := by
  obtain ⟨left,right⟩ := expandedPair a t hs
  let q := (1+3^h*b)/2
  have eq : 1+3^h*b=2*q := by unfold q; omega
  have hq : q%16=13 := by omega
  have e3 : 3^(h+1)*b=3*(3^h*b) := by rw [Nat.pow_succ]; ac_rfl
  have e4 : 4^(h+1)*b=4*(4^h*b) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨⟨h+1,2*b,?_,?_⟩,?_,?_⟩
  · rw [show 4^(h+1)*(2*b)=2*(4^(h+1)*b) by ac_rfl,e4]
    omega
  · rw [show 3^(h+1)*(2*b)=2*(3^(h+1)*b) by ac_rfl,e3]
    unfold ReverseQ64.Terminal
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · refine ⟨h+1,b,(6*q-14)/16,1+4^a*(3*t),by omega,by omega,?_,right⟩
    rw [show 4^a*(3*t)=3*(4^a*t) by ac_rfl]
    omega
  · refine ⟨((3*m+1)/2)/4,h,b,q,q/4,(1+3*(q/4))/4,by omega,by omega,eq,by omega,by omega,?_⟩
    rw [show 3*((1+3*(q/4))/4)+2=1+4^a*t by omega]
    exact left

private theorem bits (h b : Nat) :
    2^(5+2*h)*b=32*(4^h*b) := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]

private theorem target (x w : Nat) (e : 243*x+86=128*w) :
    ReverseQ64.GoodQ x ∧ 4*((27*x+10)/4)=27*x+10 := by
  have hx : x=46+128*(x/128) := by
    have hh : x+128*(112*x+40)=128*(59*w)+46 := by omega
    omega
  refine ⟨⟨11+32*(x/128),0,34+96*(x/128),by omega,?_,?_⟩,by omega⟩
  · simp only [Nat.pow_zero,Nat.one_mul]; omega
  · simp only [Nat.pow_zero,Nat.one_mul]
    unfold ReverseQ64.Terminal
    omega

theorem guards (u h a b t : Nat) (dom : Domain u h a b t) :
    let m := (K16Q64.y.at u)/4
    K16Q64.guard u ∧ K16Q64.y.at u=4*m ∧
    ForwardQ64.MinusGuard (9*m) ∧ G2 ((9*m+1)/2) ∧ G3 ((3*m+1)/2) := by
  obtain ⟨hh,hz,ht,hs⟩ := dom
  rw [bits] at hz ht
  have div4 : ∃ w, 4^h*b=4*w := by
    cases h with
    | zero => omega
    | succ i => exact ⟨4^i*b,by rw [Nat.pow_succ]; ac_rfl⟩
  obtain ⟨w,ew⟩ := div4
  have hx : 243*z.at u+86=128*w := by rw [hz,ew]; omega
  obtain ⟨g,ey⟩ := target _ _ hx
  have yz : K16Q64.y.at u=27*z.at u+10 := by
    dsimp only [K16Q64.y,K16Q64.z,Prog.at]
    omega
  refine ⟨g,by rw [yz]; omega,outer h a b t _ (by omega) ?_ hs⟩
  rw [← ht,Nat.pow_add,show (3:Nat)^2=9 by decide]
  ac_rfl

theorem transfer (u h a b t : Nat) (dom : Domain u h a b t)
    (get : BelowParent (A.at u)) : Transfer (A.at u) := by
  let m := K16Q64.y.at u/4
  obtain ⟨g,ey,g1,g2,g3⟩ := guards u h a b t dom
  have odd : m%2=1 := by
    have ez := dom.2.1
    rw [bits] at ez
    have yz : K16Q64.y.at u=27*z.at u+10 := by
      dsimp only [K16Q64.y,K16Q64.z,Prog.at]
      omega
    change K16Q64.y.at u=4*m at ey
    have emp : 9*m=1+8*(4^h*b) := by omega
    have md := congrArg (fun x : Nat => x%2) emp
    simpa only [Nat.mul_mod 9 m 2, Nat.add_mod 1 (8*(4^h*b)) 2,
      Nat.mul_mod 8 (4^h*b) 2, show 9%2=1 by decide,show 8%2=0 by decide,
      Nat.one_mul,Nat.zero_mul,Nat.mod_mod,Nat.zero_mod,Nat.add_zero,show 1%2=1 by decide] using md
  have o1 : OuterGuard (9*m) := by
    have pos : 0<m := by omega
    exact ⟨0,9*m-1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,
      Or.inl (by rw [show 1+3^0*(9*m-1)=9*m by simp only [Nat.pow_zero,Nat.one_mul]; omega]; exact Or.inl g1)⟩
  have o2 : OuterGuard ((9*m+1)/2) := by
    obtain ⟨l,d,k,r,e,f,k2,hg⟩ := g2
    exact ⟨l,d,e,Or.inr (Or.inr ⟨k,r,f,k2,hg⟩)⟩
  have o3 : OuterGuard ((3*m+1)/2) := by
    obtain ⟨k,l,d,q,v,j,e,f,k2,k3,k4,hg⟩ := g3
    have st : StageGuard q := ⟨1,v,by simpa only [Nat.pow_one] using k3,
      Or.inr ⟨j,by simpa only [Nat.pow_one] using k4,hg⟩⟩
    have es : EvenStageGuard (3*k+2) := ⟨l,d,q,f,k2,st⟩
    exact ⟨0,4*k+1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,
      Or.inr (Or.inl ⟨k,by simp only [Nat.pow_zero,Nat.one_mul]; omega,es⟩)⟩
  have triple := TerminalK16.triple m odd o1 o2 o3
  have l := shift_meet ⟨11,12⟩ 2 ⟨26,27⟩ 0 (by decide +kernel) (m-1)
  have r := shift_meet ⟨1,1⟩ 0 ⟨4,4⟩ 2 (by decide +kernel) (m-1)
  dsimp only [Prog.at] at l r
  change K16Q64.y.at u=4*m at ey
  rw [show 11+12*(m-1)=3*K16Q64.y.at u-1 by omega,
      show 26+27*(m-1)=27*m-1 by omega] at l
  rw [show 1+1*(m-1)=m by omega,show 4+4*(m-1)=K16Q64.y.at u by omega] at r
  obtain ⟨bb,ii,jj,pp⟩ := leaves u get
  exact K16Q64.conditional u g (fun x => r (triple (l x))) bb ii jj pp
end TerminalK16
