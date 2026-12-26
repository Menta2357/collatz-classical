import Q19Second
namespace Q19Even
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z j target highZ sub subAt paid)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def Guard (t : Nat) := ∃ k, z.at t=3+8*k ∧ EvenOffsetMacro.Guard (4+9*k)
def Domain (t h n R : Nat) := ∃ k m d : Nat,
  z.at t=3+8*k ∧ 4+9*k=1+4^h*m ∧ 3^h*m=1+2*4^n*d ∧ (3^n*d)%64=R

theorem admitDomain {t h n R : Nat} (ok : ReverseQ64.Terminal R) (dom : Domain t h n R) :
    Guard t := by
  obtain ⟨k,m,d,e,f,g,r⟩ := dom
  refine ⟨k,e,h,m,1+4^n*d,f,?_,Or.inl ⟨n,d,rfl,?_⟩⟩
  · rw [g,Nat.mul_assoc];omega
  · unfold ReverseQ64.Terminal at ok ⊢
    rw [r]
    omega

theorem disjoint (t : Nat) (g : Guard t) : ¬Q19Second.Guard t := by
  obtain ⟨k,e,_⟩ := g
  rintro ⟨l,f,_⟩
  omega

theorem bridge (t : Nat) (h : Guard t) : Converges (x.at t) → Converges (target.at t) := by
  obtain ⟨k,e,hk⟩ := h
  have l := shift_meet x 2 z 0 (by decide +kernel) t
  have r := shift_meet highZ 0 target 2 (by decide +kernel) t
  have f := shift_meet ⟨3,8⟩ 2 ⟨8,18⟩ 0 (by decide +kernel) k
  have g := shift_meet ⟨20,54⟩ 0 ⟨80,216⟩ 2 (by decide +kernel) k
  dsimp only [Prog.at] at f g
  have core := Offset4Macro.rule (8+18*k) (.inl ⟨4+9*k,by omega,hk⟩)
  rw [show 3*(8+18*k)-4=20+54*k by omega] at core
  rw [e] at l
  rw [show highZ.at t=27*z.at t-1 by dsimp [highZ,z,Prog.at];omega,e,
      show 27*(3+8*k)-1=80+216*k by omega] at r
  exact fun a => r (g (core (f (l a))))

open Q19Mask (entry goal firstP mid lower upper nine q lastP)
theorem link (t : Nat) (h : Guard t) (get : Get (org t)) :
    Converges (Rest28Shadow34.m (Q19Mask.w (u t))) →
    Converges (3*Rest28Shadow34.m (Q19Mask.w (u t))-2) := by
  obtain ⟨p1,p2,p3⟩ := paid t get

  have b1 := shift_meet (xp (sub lastP)) 0 (xp j) 7 (by decide +kernel) t
  have b2 := shift_meet (yp j) 10 x 0 (by decide +kernel) t
  have b3 := shift_meet target 0 (sub lower) 13 (by decide +kernel) t
  rw [xp_at,xp_at,subAt] at b1
  rw [yp_at] at b2
  rw [subAt] at b3
  have e1 := shift_meet entry 1 (xp firstP) 0 (by decide +kernel) (u t)
  have e2 := shift_meet (yp firstP) 14 nine 0 (by decide +kernel) (u t)
  have e3 := shift_meet nine 5 upper 0 (by decide +kernel) (u t)
  have e4 := shift_meet upper 0 (xp mid) 2 (by decide +kernel) (u t)
  have e5 := shift_meet (yp mid) 12 (xp lastP) 0 (by decide +kernel) (u t)
  have e7 := shift_meet lower 0 q 5 (by decide +kernel) (u t)
  have e8 := shift_meet q 0 goal 15 (by decide +kernel) (u t)
  rw [xp_at] at e1 e4
  rw [yp_at] at e2
  rw [yp_at,xp_at] at e5
  rw [show Rest28Shadow34.m (Q19Mask.w (u t))=entry.at (u t) by dsimp [Rest28Shadow34.m,Q19Mask.w,entry,Prog.at];omega,
      show 3*entry.at (u t)-2=goal.at (u t) by dsimp [entry,goal,Prog.at];omega]
  intro start
  apply e8
  apply e7
  apply b3
  apply bridge t h
  apply b2
  apply p3
  apply b1
  exact e5 (p2 (e4 (e3 (e2 (p1 (e1 start))))))

theorem transfer (t : Nat) (h : Guard t) (get : Get (org t)) : Transfer (org t) :=
  Rest28Triple.route _ (link t h get) get

theorem result (t : Nat) (h : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t h⟩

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


private theorem pow4 (n : Nat) : 2^(2*n)=4^n := by rw [Nat.pow_mul]

def k0 := 2608894269572005982409668437596683903
def slope := 5474401089420219382077155933569751763
def P := 4+9*k0
def D := 9*slope

theorem crt (h n R : Nat) (_ok : ReverseQ64.Terminal R) (lt : R<64) :
    ∃ t₀ : Nat, ∀ v : Nat, Domain (t₀+2^(10+2*h+2*n)*v) h n R := by
  have od : D%2=1 := by decide +kernel
  let E := 3^h*D
  have oe : E%2=1 := oddmul (odd3 _) od
  obtain ⟨a,m,ha⟩ := solve P D 1 (2*h) od
  rw [pow4] at ha
  obtain ⟨b,d,hb⟩ := solve (3^h*m) E 1 (1+2*n) oe
  rw [Nat.pow_add,Nat.pow_one,pow4] at hb
  obtain ⟨c,r,hc⟩ := solve (3^n*d) (3^n*E) R 6 (oddmul (odd3 _) oe)
  let L := 2*4^n
  refine ⟨3+8*(a+4^h*(b+L*c)),fun v => ?_⟩
  let i := c+64*v
  let l := b+L*i
  let w := a+4^h*l
  have period : 2^(10+2*h+2*n)=8*(4^h*(L*64)) := by
    rw [show 10+2*h+2*n=3+(2*h+((1+2*n)+6)) by omega,
      Nat.pow_add,Nat.pow_add 2 (2*h),Nat.pow_add 2 (1+2*n),Nat.pow_add 2 1,pow4,pow4]
  have index : 3+8*(a+4^h*(b+L*c))+2^(10+2*h+2*n)*v=3+8*w := by
    rw [period]
    dsimp only [w,l,i]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [index]
  refine ⟨k0+slope*w,m+D*l,d+E*i,?_,?_,?_,?_⟩
  · dsimp [z,Prog.at,k0,slope];omega
  · rw [Nat.mul_add 9,← Nat.add_assoc,← Nat.mul_assoc 9]
    exact line ha l
  · rw [Nat.mul_add,← Nat.mul_assoc (3^h) D]
    exact line hb i
  · have er : R<64 := lt
    rw [Nat.mul_add,← Nat.mul_assoc (3^n) E]
    have last : 3^n*d+3^n*E*i=R+64*(r+3^n*E*v) := line hc v
    rw [last,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt er]

theorem allHeights (h n R : Nat) (ok : ReverseQ64.Terminal R) (lt : R<64) :
    ∃ t₀ : Nat, ∀ v : Nat, Guard (t₀+2^(10+2*h+2*n)*v) := by
  obtain ⟨t₀,f⟩ := crt h n R ok lt
  exact ⟨t₀,fun v => admitDomain ok (f v)⟩

theorem exampleDomain (v : Nat) : Domain (779+1024*v) 0 0 2 := by
  let k := 533625799943333286043893793993862604914+128*slope*v
  let m := 3+9*k
  let d := (m-1)/2
  refine ⟨k,m,d,?_,?_,?_,?_⟩ <;> dsimp [k,m,d,slope,z,Prog.at] <;> omega
theorem family (v : Nat) (get : Get (org (779+1024*v))) : Transfer (org (779+1024*v)) :=
  transfer _ (admitDomain (Or.inl (by decide)) (exampleDomain v)) get
end Q19Even
