import RepairWall
import Q19Last
namespace RepairBoth
open RepairCore Phase85Unweighted CentralBridge
open Q19Decode (Walk)
open CollatzCharacterBridge.CoberturaInverted
open K16Q64
open ExpandedK16 (BelowParent leaves)
open TerminalK16 (NewGuard StageGuard EvenStageGuard OuterGuard G3)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

-- Failing the old decoder at any even endpoint is independent of reachability.
def Repaired (s : Nat) := ∃ n e, Walk (n+1) s e ∧ e%2=0 ∧ Pass e

theorem reentry {s : Nat} (g : Repaired s) :
    s%128=113 ∧ Pass s ∧ ¬∃ tag i, Q19Rec.Derives tag i s := by
  obtain ⟨_,_,w,ev,p⟩ := g
  refine ⟨?_,lift w p,rejects w ev⟩
  cases w; omega

def Guard1021 (t : Nat) := Repaired (Q19Second.z.at t)
theorem outside1021 (t : Nat) (g : Guard1021 t) : ¬Q19Rec.Guard t := by
  rintro ⟨tag,n,d⟩
  exact (reentry g).2.2 ⟨tag,n+1,d⟩

section
open Q19Second (org x target highZ)
theorem transfer1021 (t : Nat) (p : Pass (Q19Second.z.at t)) (get : Rest28Triple.Get (org t)) :
    Transfer (org t) := by
  apply Q19Last.transfer_of_bridge t get
  have l := shift_meet x 2 Q19Second.z 0 (by decide +kernel) t
  have r := shift_meet highZ 0 target 2 (by decide +kernel) t
  rw [show highZ.at t=Hi (Q19Second.z.at t) by dsimp [highZ,Hi,Q19Second.z,Prog.at];omega] at r
  exact fun a => r ((sound p).mp (l a))

theorem result1021 (t : Nat) (g : Guard1021 t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧
    (Rest28Triple.Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u t))).1,
   (Rest28Mixed.fresh (Q19Mask.w (Q19Second.u t))).2, transfer1021 t (reentry g).2.1⟩
end

-- Arithmetic preimages only. Neither CRT theorem requires successful repair.
def Landing (R p n s : Nat) := ∃ v, Walk n s (R+2^p*v)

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


private theorem period (h a N : Nat) :
    10+2*h+2*a+(3+N)=(5+2*h)+((5+2*a)+(3+N)) := by omega
private theorem finalEq (A B C D E F N : Nat)
    (e : 1+3*(A*B)+3*(A*C)*D=8*E+2^(3+N)*F) :
    1+3*(A*(B+C*D))=8*(E+2^N*F) := by
  rw [Nat.pow_add 2 3 N] at e
  rw [Nat.mul_add A,← Nat.mul_assoc A C D,Nat.mul_add 3,← Nat.add_assoc,
      ← Nat.mul_assoc 3 (A*C),e,Nat.mul_add 8 E,← Nat.mul_assoc 8]


theorem progression (R p n : Nat) :
    ∃ S, ∀ v, Landing R p n (S+2^(p+7*n)*v) := by
  induction n with
  | zero => exact ⟨R,fun v => ⟨v,.nil _⟩⟩
  | succ n ih =>
    obtain ⟨S,h⟩ := ih
    obtain ⟨k,b,e⟩ := solve 8 9 S (p+7*n) (by decide)
    refine ⟨113+128*k,fun v => ?_⟩
    obtain ⟨j,w⟩ := h (b+9*v)
    rw [← line e v] at w
    refine ⟨j,?_⟩
    rw [show p+7*(n+1)=p+7*n+7 by omega,
        show 113+128*k+2^(p+7*n+7)*v=113+128*(k+2^(p+7*n)*v) by
          rw [Nat.pow_add 2 (p+7*n) 7, Nat.mul_add 128,← Nat.add_assoc]
          congr 1
          change 2^(p+7*n)*128*v=128*(2^(p+7*n)*v)
          ac_rfl]
    exact .step _ w

theorem crt1021 (R p n : Nat) : ∃ t, ∀ v,
    Landing R p (n+1) (Q19Second.z.at (t+2^(p+7*(n+1))*v)) := by
  obtain ⟨S,f⟩ := progression R p (n+1)
  obtain ⟨t,b,e⟩ := solve Q19Second.z.a Q19Second.z.d S (p+7*(n+1)) (by decide +kernel)
  refine ⟨t,fun v => ?_⟩
  unfold Prog.at
  rw [line e v]
  exact f _

def Frame (u h a b t s : Nat) : Prop :=
  1 ≤ h ∧ 243*z.at u+86=2^(5+2*h)*b ∧
  3^(h+2)*b=1+2^(5+2*a)*t ∧ 1+3*(3^a*t)=8*s

theorem crt167 (R p h a n : Nat) (hh : 1 ≤ h) :
    ∃ u₀ : Nat, ∀ w : Nat, ∃ b t s : Nat,
      Frame (u₀+2^(10+2*h+2*a+(3+(p+7*(n+1))))*w) h a b t s ∧ Landing R p (n+1) s := by
  obtain ⟨R₀,walk⟩ := progression R p (n+1)
  let N := p+7*(n+1)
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

  obtain ⟨v,k,K⟩ := solve (1+3*(3^a*t₀)) (3*f) (8*R₀) (3+N) (oddmul (by decide) of')
  refine ⟨x+l*(y+m*v),fun w => ?_⟩
  let j := v+2^(3+N)*w
  let i := y+m*j
  have step : 2^(10+2*h+2*a+(3+N))=l*(m*2^(3+N)) := by
    rw [period h a N,
      Nat.pow_add,Nat.pow_add 2 (5+2*a)]
  have eu : x+l*(y+m*v)+2^(10+2*h+2*a+(3+N))*w=x+l*i := by
    rw [step]
    dsimp only [i,j]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  unfold N at eu
  rw [eu]
  have ek : 1+3*(3^a*(t₀+e*j))=8*(R₀+2^N*(k+3*f*w)) := by
    exact finalEq _ _ _ _ _ _ _ (line K w)
  have path := walk (k+3*f*w)
  refine ⟨b₀+d*i,t₀+e*j,_,⟨hh,?_,?_,ek⟩,path⟩
  · have ee := line E i
    rw [Nat.zero_add] at ee
    dsimp only [z,Prog.at]
    rw [Nat.mul_add,← Nat.mul_assoc 243, Nat.add_right_comm]
    exact ee
  · rw [Nat.mul_add,← Nat.mul_assoc (3^(h+2)) d i]
    exact line H j

def Seed (c : Nat) := ∃ s, 1+3*c=8*s ∧ Repaired s
def EndGuard (q : Nat) := ∃ s, q=4*s ∧ Repaired s

theorem outside167 (c : Nat) (g : Seed c) : ¬Rec167.Seed c := by
  obtain ⟨s,e,w⟩ := g
  rintro ⟨tag,n,r,f,d⟩
  have : r=s := by omega
  subst r
  exact (reentry w).2.2 ⟨tag,n+1,d⟩

-- The two-step end and arithmetic wiring follow Rec167, now with the reverse
-- direction of the equivalence proved in RepairCore.sound.
theorem endRule (q : Nat) (g : EndGuard q) : Converges (3*q-1) → Converges q := by
  obtain ⟨s,rfl,d⟩ := g
  have h : 0<s := by have := (reentry d).1; omega
  have l := shift_meet ⟨11,12⟩ 2 ⟨26,27⟩ 0 (by decide +kernel) (s-1)
  have r := shift_meet ⟨1,1⟩ 0 ⟨4,4⟩ 2 (by decide +kernel) (s-1)
  dsimp only [Prog.at] at l r
  rw [show 11+12*(s-1)=3*(4*s)-1 by omega,show 26+27*(s-1)=27*s-1 by omega] at l
  rw [show 1+1*(s-1)=s by omega,show 4+4*(s-1)=4*s by omega] at r
  exact fun a => r ((sound (reentry d).2.1).mpr (l a))

def RightGuard (p : Nat) := ∃ h m q : Nat, p=1+4^h*m ∧ 1+3^h*m=2*q ∧ EndGuard q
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

theorem newRule (p : Nat) (g : RightGuard p) : Converges (3*p-2) → Converges p := by
  obtain ⟨h,m,q,rfl,e,hg⟩ := g
  rw [show 3*(1+4^h*m)-2=1+3*(4^h*m) by omega]
  apply TerminalK16.normalize
  rw [e]
  exact evenEnd q hg
theorem offset4Even (q : Nat) (g : RightGuard q) : Converges (3*(2*q)-4) → Converges (2*q) := by
  by_cases hq : q=0
  · subst q; simp only [Nat.mul_zero, Nat.zero_sub]; exact fun a => a
  have l := shift_meet ⟨0,1⟩ 0 ⟨0,2⟩ 1 (by decide +kernel) q
  have r := shift_meet ⟨2,6⟩ 1 ⟨1,3⟩ 0 (by decide +kernel) (q-1)
  dsimp [Prog.at] at l r
  simp only [Nat.zero_add,Nat.one_mul] at l
  rw [show 1+3*(q-1)=3*q-2 by omega,show 2+6*(q-1)=3*(2*q)-4 by omega] at r
  exact fun a => l (newRule q g (r a))


private theorem outerPlus (k q : Nat) (e : 9*k+8=2*q) (h : RightGuard q) :
    Converges (3*(16*k+12)-1) → Converges (16*k+12) := by
    have l := shift_meet ⟨8,9⟩ 0 ⟨12,16⟩ 4 (by decide +kernel) k
    have r := shift_meet ⟨35,48⟩ 4 ⟨20,27⟩ 0 (by decide +kernel) k
    dsimp [Prog.at] at l r
    rw [show 12+16*k=16*k+12 by omega,show 8+9*k=2*q by omega] at l
    rw [show 20+27*k=3*(2*q)-4 by omega,show 35+48*k=3*(16*k+12)-1 by omega] at r
    exact fun a => l (offset4Even q h (r a))
def Domain (u h a b t : Nat) : Prop :=
  1 ≤ h ∧ 243*z.at u+86=2^(5+2*h)*b ∧
  3^(h+2)*b=1+2^(5+2*a)*t ∧ Seed (3^a*t)

private theorem direct (p : Nat) (pos : 0<p) (ok : ReverseQ64.Terminal (p-1)) :
    TerminalK16.EndGuard p := by
  refine Or.inl ⟨0,p-1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,Or.inl (Or.inl ?_)⟩
  exact ⟨0,p-1,by simp only [Nat.pow_zero,Nat.one_mul],
    by simpa only [Nat.pow_zero,Nat.one_mul] using ok⟩


theorem expandedPair (a t : Nat) (hs : Seed (3^a*t)) :
    NewGuard (1+4^a*t) ∧ RightGuard (1+4^a*(3*t)) := by
  obtain ⟨s,e,d⟩ := hs
  have shape : s%128=113 := (reentry d).1
  constructor
  · refine ⟨a,t,(1+3^a*t)/2,rfl,by omega,direct _ (by omega) ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · refine ⟨a,3*t,4*s,rfl,?_,⟨s,rfl,d⟩⟩
    rw [show 3^a*(3*t)=3*(3^a*t) by ac_rfl];omega
def G2 (p : Nat) : Prop := ∃ l b k r : Nat,
  p=1+4^l*b ∧ 1+3^l*b=16*k+12 ∧ 9*k+8=2*r ∧ RightGuard r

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

theorem transfer167 (u h a b t : Nat) (dom : Domain u h a b t)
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
  have o2 : Converges (3*((9*m+1)/2)-1) → Converges ((9*m+1)/2) := by
    obtain ⟨l,d,k,r,e,f,k2,hg⟩ := g2
    rw [e,show 3*(1+4^l*d)-1=2+3*(4^l*d) by omega]
    apply Rec167.outerNormalize
    rw [f]
    exact outerPlus k r k2 hg
  have o3 : OuterGuard ((3*m+1)/2) := by
    obtain ⟨k,l,d,q,v,j,e,f,k2,k3,k4,hg⟩ := g3
    have st : StageGuard q := ⟨1,v,by simpa only [Nat.pow_one] using k3,
      Or.inr ⟨j,by simpa only [Nat.pow_one] using k4,hg⟩⟩
    have es : EvenStageGuard (3*k+2) := ⟨l,d,q,f,k2,st⟩
    exact ⟨0,4*k+1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,
      Or.inr (Or.inl ⟨k,by simp only [Nat.pow_zero,Nat.one_mul]; omega,es⟩)⟩
  have triple := Rec167.triple m odd o1 o2 o3
  have l := shift_meet ⟨11,12⟩ 2 ⟨26,27⟩ 0 (by decide +kernel) (m-1)
  have r := shift_meet ⟨1,1⟩ 0 ⟨4,4⟩ 2 (by decide +kernel) (m-1)
  dsimp only [Prog.at] at l r
  change K16Q64.y.at u=4*m at ey
  rw [show 11+12*(m-1)=3*K16Q64.y.at u-1 by omega,
      show 26+27*(m-1)=27*m-1 by omega] at l
  rw [show 1+1*(m-1)=m by omega,show 4+4*(m-1)=K16Q64.y.at u by omega] at r
  obtain ⟨bb,ii,jj,pp⟩ := leaves u get
  exact K16Q64.conditional u g (fun x => r (triple (l x))) bb ii jj pp


theorem result167 {u h a b t s} (f : Frame u h a b t s) (g : Repaired s) :
    ¬Rec167.Domain u h a b t ∧ (BelowParent (A.at u) → Transfer (A.at u)) := by
  obtain ⟨hh,hz,ht,e⟩ := f
  have seed : Seed (3^a*t) := ⟨s,e,g⟩
  exact ⟨fun old => outside167 _ seed old.2.2.2,transfer167 u h a b t ⟨hh,hz,ht,seed⟩⟩

theorem positive {s n R : Nat} (g : Landing R 13 (n+1) s) (r : R=118 ∨ R=354) :
    Repaired s := by
  obtain ⟨v,w⟩ := g
  refine ⟨n,_,w,?_,?_⟩
  · rcases r with rfl|rfl <;> omega
  · rcases r with rfl|rfl
    · exact hit118 v
    · exact hit354 v

theorem negative {s n : Nat} (g : Landing 65536 16 (n+1) s) :
    ¬Pass s ∧ ¬∃ tag i, Q19Rec.Derives tag i s := by
  obtain ⟨v,w⟩ := g
  exact ⟨impossible w (wall v),rejects w (by omega)⟩
end RepairBoth
