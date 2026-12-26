import Q19Z1
namespace Q19Pre
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z j target highZ sub subAt paid)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384


def T (w : Nat) := 74+128*w
def d0 : Prog := ⟨3199637746136028312396526709251764425,5474401089420219382077155933569751763⟩
def aux : Prog := ⟨80899482766501061528247983957377944967,138414486804106287586345868542603106304⟩
def row (p : Prog) : Prog := ⟨p.at 74,p.d*128⟩
def low : Prog := ⟨192*d0.a-1,192*d0.d⟩
def Guard (t : Nat) := ∃ w n d : Nat, t=T w ∧ d0.at w=2^n*d ∧
  (3^(n+7)*d)%4=3 ∧ ReverseAdaptiveQ64.Terminal (3*(3^(n+7)*d))
private theorem atRow (p : Prog) (w : Nat) : (row p).at w=p.at (T w) := by
  dsimp [row,Prog.at,T]
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]

theorem price (w : Nat) : P53Balance.NewDown (org (T w)) (aux.at w) := by
  let A := Q19Second.A+Q19Second.D*74
  let D := Q19Second.D*128
  rw [show org (T w)=A+D*w by
    unfold org Q19Mask.org Q19Mask.w u T A D Q19Second.A Q19Second.D Q19Mask.A Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad;omega]
  exact AutoRank.sound P53Balance.weights522 ⟨A,D,aux.a,aux.d⟩ (by decide +kernel) w

theorem ladder (v n d : Nat) (e : v+1=2^n*d)
    (a : (3^n*d)%4=3) (b : ReverseAdaptiveQ64.Terminal (3*(3^n*d))) :
    Converges v → Converges (27*v+26) := by
  have f := ShadowMacroSymm.adaptiveForward n v d e (Or.inl a)
  have g := ShadowMacroSymm.adaptiveForward n (3*v+2) (3*d) (by
    rw [show 2^n*(3*d)=3*(2^n*d) by ac_rfl];omega) (by
    rw [show 3^n*(3*d)=3*(3^n*d) by ac_rfl];exact b)
  have i := ShadowMacroSymm.adaptiveForward n (9*v+8) (9*d) (by
    rw [show 2^n*(9*d)=9*(2^n*d) by ac_rfl];omega) (by
    rw [show 3^n*(9*d)=9*(3^n*d) by ac_rfl];exact Or.inl (by omega))
  rw [show 3*(3*v+2)+2=9*v+8 by omega] at g
  rw [show 3*(9*v+8)+2=27*v+26 by omega] at i
  exact fun hv => i (g (f hv))

theorem bridge (t : Nat) (h : Guard t) (get : Get (org t)) :
    Converges (yp j |>.at t) → Converges (target.at t) := by
  obtain ⟨w,n,d,rfl,e,a,b⟩ := h
  have pay := ShadowHeights.pay (p:=aux) (by decide +kernel) (price w)
    (by dsimp [aux,Prog.at];omega) (by decide +kernel) get
  have f := shift_meet (row (yp j)) 8 (xp aux) 0 (by decide +kernel) w
  have g := shift_meet (yp aux) 5 low 0 (by decide +kernel) w
  have r := shift_meet ⟨27*low.a+26,27*low.d⟩ 0 (row target) 3 (by decide +kernel) w
  rw [atRow,xp_at] at f
  rw [yp_at] at g
  rw [atRow,show (Prog.mk (27*low.a+26) (27*low.d)).at w=27*low.at w+26 by dsimp [Prog.at,low,d0];omega] at r
  have eq : low.at w+1=2^(n+6)*(3*d) := by
    rw [Nat.pow_add,show 2^n*2^6*(3*d)=192*(2^n*d) by change 2^n*64*(3*d)=192*(2^n*d); rw [show 192=64*3 by decide];ac_rfl,←e]
    dsimp [low,d0,Prog.at];omega
  have k := ladder _ _ _ eq
  rw [show 3^(n+6)*(3*d)=3^(n+7)*d by rw [Nat.pow_succ 3 (n+6),Nat.mul_assoc]] at k
  exact fun c => r (k a b (g (pay (f c))))

open Q19Mask (entry goal firstP mid lower upper nine q lastP)
theorem link (t : Nat) (h : Guard t) (get : Get (org t)) :
    Converges (Rest28Shadow34.m (Q19Mask.w (u t))) →
    Converges (3*Rest28Shadow34.m (Q19Mask.w (u t))-2) := by
  obtain ⟨p1,p2,p3⟩ := paid t get

  have b1 := shift_meet (xp (sub lastP)) 0 (xp j) 7 (by decide +kernel) t
  have b2 := bridge t h get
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



theorem disjoint (t : Nat) (h : Guard t) :
    ¬Q19Second.Guard t ∧ ¬Q19Even.Guard t ∧ ¬Q19Z1.Guard t := by
  obtain ⟨w,_,_,rfl,_⟩ := h
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨k,e,_⟩ <;> dsimp [z,Prog.at,T] at e <;> omega

theorem crt (n : Nat) : ∃ t : Nat, ∀ v : Nat, Guard (t+2^(n+17)*v) := by
  obtain ⟨a,d,ea⟩ := solve d0.a d0.d 0 n (by decide)
  have ha (i : Nat) := line ea i
  simp only [Nat.zero_add] at ha
  let L := 3^(n+7)
  obtain ⟨b,r,eb⟩ := solve (L*d) (L*d0.d) 915 10 (oddmul (odd3 _) (by decide))
  refine ⟨T (a+2^n*b),fun v => ?_⟩
  let i := b+1024*v
  refine ⟨a+2^n*i,n,d+d0.d*i,?_,ha i,?_⟩
  · have per : 2^(n+17)=128*(2^n*1024) := by
      rw [Nat.pow_add 2 n 17,show 2^17=128*1024 by decide]
      ac_rfl
    rw [per]
    unfold T i
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  · have last : L*d+L*d0.d*i=915+1024*(r+L*d0.d*v) := line eb v
    change (L*(d+d0.d*i))%4=3 ∧ ReverseAdaptiveQ64.Terminal (3*(L*(d+d0.d*i)))
    rw [Nat.mul_add L,← Nat.mul_assoc L,last]
    let c := r+L*d0.d*v
    exact ⟨by omega,Or.inr ⟨686+768*c,by unfold c;omega,171+192*c,0,514+576*c,
      by omega,by simp;omega,Or.inl (by simp;omega)⟩⟩
end Q19Pre
