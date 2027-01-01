import Q19Z1
namespace Q19Rec
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z j target highZ sub subAt paid)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

inductive Ended : Nat → Nat → Prop
| seven (k : Nat) (ok : Offset4Macro.Guard (17+18*k)) : Ended 7 (7+8*k)
| three (k : Nat) (ok : EvenOffsetMacro.Guard (4+9*k)) : Ended 3 (3+8*k)
| fortyNine (k : Nat) (ok : Offset2Expanded.Guard (11+27*k)) : Ended 49 (49+128*k)

inductive Derives (tag : Nat) : Nat → Nat → Prop
| base {s : Nat} (ok : Ended tag s) : Derives tag 0 s
| step {n : Nat} (k : Nat) (d : Derives tag n (8+9*k)) : Derives tag (n+1) (113+128*k)

def Guard (t : Nat) := ∃ tag n, Derives tag (n+1) (z.at t)
def Q (s : Nat) := Converges s → Converges (27*s-1)

theorem descent (k : Nat) : 8+9*k < 113+128*k ∧ 128*(8+9*k)=9*(113+128*k)+7 := by omega

theorem terminal {tag s : Nat} (ok : Ended tag s) : Q s := by
  unfold Q
  cases ok with
  | seven k hk =>
    have f := shift_meet ⟨7,8⟩ 2 ⟨17,18⟩ 0 (by decide +kernel) k
    have g := shift_meet ⟨47,54⟩ 0 ⟨188,216⟩ 2 (by decide +kernel) k
    dsimp only [Prog.at] at f g
    have core := Offset4Macro.rule _ hk
    rw [show 3*(17+18*k)-4=47+54*k by omega] at core
    rw [show 27*(7+8*k)-1=188+216*k by omega]
    exact fun a => g (core (f a))
  | three k hk =>
    have f := shift_meet ⟨3,8⟩ 2 ⟨8,18⟩ 0 (by decide +kernel) k
    have g := shift_meet ⟨20,54⟩ 0 ⟨80,216⟩ 2 (by decide +kernel) k
    dsimp only [Prog.at] at f g
    have core := Offset4Macro.rule (8+18*k) (.inl ⟨4+9*k,by omega,hk⟩)
    rw [show 3*(8+18*k)-4=20+54*k by omega] at core
    rw [show 27*(3+8*k)-1=80+216*k by omega]
    exact fun a => g (core (f a))
  | fortyNine k hk =>
    have f := shift_meet ⟨49,128⟩ 7 ⟨11,27⟩ 0 (by decide +kernel) k
    have g := shift_meet ⟨31,81⟩ 0 ⟨1322,3456⟩ 7 (by decide +kernel) k
    dsimp only [Prog.at] at f g
    have core := Offset2Expanded.rule _ hk
    rw [show 3*(11+27*k)-2=31+81*k by omega] at core
    rw [show 27*(49+128*k)-1=1322+3456*k by omega]
    exact fun a => g (core (f a))

theorem sound {tag n s : Nat} (d : Derives tag n s) : Q s := by
  induction d with
  | base h => exact terminal h
  | step k _ ih =>
    have l := shift_meet ⟨113,128⟩ 7 ⟨8,9⟩ 0 (by decide +kernel) k
    have r := shift_meet ⟨215,243⟩ 0 ⟨3050,3456⟩ 7 (by decide +kernel) k
    dsimp only [Prog.at] at l r
    unfold Q at ih ⊢
    rw [show 27*(8+9*k)-1=215+243*k by omega] at ih
    rw [show 27*(113+128*k)-1=3050+3456*k by omega]
    exact fun a => r (ih (l a))

private theorem shape {tag s : Nat} (e : Ended tag s) :
    (tag=7 ∧ s%8=7) ∨ (tag=3 ∧ s%8=3) ∨ (tag=49 ∧ s%128=49) := by
  cases e <;> omega

theorem unique {i j m n s : Nat} (d : Derives i m s) (f : Derives j n s) :
    i=j ∧ m=n := by
  induction d generalizing n with
  | base e =>
    have a := shape e
    cases f with
    | base b => have c := shape b; omega
    | step => omega
  | step k _ ih =>
    generalize eq : 113+128*k = s' at f
    cases f with
    | base e => have a := shape e; omega
    | step k' g =>
      have ee : k'=k := by omega
      subst k'
      have h := ih g
      omega

theorem disjoint (t : Nat) (h : Guard t) :
    ¬Q19Second.Guard t ∧ ¬Q19Even.Guard t ∧ ¬Q19Z1.Guard t := by
  obtain ⟨i,n,d⟩ := h
  generalize eq : z.at t = s at d
  cases d with
  | step k _ => refine ⟨?_,?_,?_⟩ <;> rintro ⟨l,e,_⟩ <;> omega

theorem bridge (t : Nat) (h : Guard t) : Converges (x.at t) → Converges (target.at t) := by
  obtain ⟨_,_,d⟩ := h
  have l := shift_meet x 2 z 0 (by decide +kernel) t
  have r := shift_meet highZ 0 target 2 (by decide +kernel) t
  rw [show highZ.at t=27*z.at t-1 by dsimp [highZ,z,Prog.at];omega] at r
  exact fun a => r (sound d (l a))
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


theorem preimage {tag n R p : Nat} (ok : ∀ v, Derives tag n (R+2^p*v)) :
    ∃ S, (∃ b, 9*S+7=128*(R+2^p*b)) ∧
      ∀ v, Derives tag (n+1) (S+2^(p+7)*v) := by
  obtain ⟨k,b,e⟩ := solve 8 9 R p (by decide)
  refine ⟨113+128*k,?_,fun v => ?_⟩
  · exact ⟨b,by omega⟩
  · have f := ok (b+9*v)
    rw [← line e v] at f
    rw [show 113+128*k+2^(p+7)*v=113+128*(k+2^p*v) by
      rw [Nat.pow_add 2 p 7, Nat.mul_add 128,← Nat.add_assoc]
      congr 1
      change 2^p*128*v=128*(2^p*v)
      ac_rfl]
    exact .step _ f

theorem progression {tag R p : Nat} (term : ∀ v, Ended tag (R+2^p*v)) (n : Nat) :
    ∃ S, ∀ v, Derives tag n (S+2^(p+7*n)*v) := by
  induction n with
  | zero => exact ⟨R,fun v => .base (term v)⟩
  | succ n ih =>
    obtain ⟨_,f⟩ := ih
    obtain ⟨S,_,g⟩ := preimage f
    rw [show p+7*(n+1)=p+7*n+7 by omega]
    exact ⟨S,g⟩

theorem allDepths {tag R p : Nat} (term : ∀ v, Ended tag (R+2^p*v)) (n : Nat) :
    ∃ t, ∀ v, Derives tag n (z.at (t+2^(p+7*n)*v)) := by
  obtain ⟨S,f⟩ := progression term n
  obtain ⟨t,b,e⟩ := solve z.a z.d S (p+7*n) (by decide +kernel)
  refine ⟨t,fun v => ?_⟩
  unfold Prog.at
  rw [line e v]
  exact f _

theorem seed (v : Nat) : Ended 7 (5263+2^13*v) := by
  rw [show 5263+2^13*v=7+8*(657+1024*v) by omega]
  apply Ended.seven
  let a := 740+1152*v
  let q := 3330+5184*v
  refine Or.inr ⟨a,by unfold a;omega,Or.inr ⟨q,by unfold q a;omega,0,q,by simp [Nat.add_comm],?_⟩⟩
  simp only [Nat.pow_zero,Nat.one_mul]
  exact Or.inl (by unfold q;omega)

theorem family (v : Nat) : Guard (530037+1048576*v) := by
  let k := 22669059204561821375060488636259457651727+8192*z.d*v
  have e : z.at (530037+1048576*v)=113+128*k := by dsimp [z,Prog.at,k];omega
  refine ⟨7,0,?_⟩
  rw [e]
  apply Derives.step
  apply Derives.base
  rw [show 8+9*k=5263+2^13*((8+9*k)/8192) by dsimp [k,z];omega]
  exact seed _
end Q19Rec
