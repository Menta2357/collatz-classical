import Q19C1
namespace Q19All
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Rest28Shadow34 (ad)
open Q19Second (org u x z j target highZ sub subAt paid)
open P53Balance (NewDown weights522)
open Q19Point (pt GoodPoint congested decoder)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def K : Prog := ⟨878607582877114017391778706185524135,1081363178157080371768327097989086768⟩
def low : Prog := ⟨6671926332473084569568819550096323906,16423203268260658146231467800709255289⟩
def twice (p : Prog) : Prog := ⟨p.a,p.d*2⟩
private theorem atTwo (p : Prog) (v : Nat) : (twice p).at v=p.at (2*v) := by
  dsimp [twice,Prog.at];rw [Nat.mul_assoc]
def Exit (c : Nat) := (c%16=3 ∧ ReverseAdaptiveQ64.Terminal (3*c)) ∨ ∃ bs, Q19C1.End c bs
def Stage (t h d : Nat) := z.at t=2^h*d ∧ Exit (3^h*d) ∧ (3^h*d%4=1 → 3≤h)
def Guard (t : Nat) := ∃ h d, 1≤h ∧ Stage t h d
def Extra (t : Nat) := Guard t ∧ t%128≠74

theorem price (t : Nat) (h : AutoRank.wt weights522 (K.at t) ≤ 567) :
    NewDown (org t) (K.at t) := by
  have l := Nat.mul_le_mul_right (2*org t+1)
    (show 1 ≤ AutoRank.wt weights522 (org t) from AutoRank.baseBound _ _)
  have hi := Nat.mul_le_mul_right (2*K.at t+1) h
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at l
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 l))
  clear l hi h
  dsimp [org,u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,ad,K,Prog.at]
  omega

theorem pay (t : Nat) (ok : GoodPoint (K.at t)) (get : Get (org t)) : Transfer (K.at t) := by
  obtain ⟨leaf,sep,gate,wt⟩ := ok
  have ne := Q19Exact.notPhase (p:=pt (K.at t)) (n:=167) 0 leaf.2.2.2.1.2.2.2.1
  have eq : (pt (K.at t)).at 0 = K.at t := by simp [pt,Prog.at]
  have pr := price t wt
  have tri : K.at t%16=7 := by dsimp [K,Prog.at];omega
  rw [← eq] at tri pr ⊢
  exact Q19Exact.payExact leaf sep pr ⟨ne,by omega⟩ gate get

def slice (r m : Nat) : Prog := ⟨K.at r,K.d*m⟩
private theorem point (r m t : Nat) (h : t%m=r)
    (ok : congested (slice r m)=[] ∧ AutoRank.high weights522 (slice r m).a (slice r m).d ≤ 567) :
    GoodPoint (K.at t) := by
  have eq : K.at t=(slice r m).at (t/m) := by
    dsimp only [slice,Prog.at]
    rw [Nat.mul_assoc, Nat.add_assoc,← Nat.mul_add,← h,Nat.mod_add_div]
  rw [eq,decoder]
  refine ⟨?_,?_,Nat.le_trans (AutoRank.upper weights522 _ _ _) ok.2⟩
  · dsimp [slice,K,Prog.at];omega
  · rw [ok.1];rfl

private theorem residue (t : Nat) : z.at t=2+83*t+128*(z.a/128+z.d/128*t) := by
  dsimp [z,Prog.at];omega

theorem admitPoint {t h d : Nat} (hh : 1≤h) (s : Stage t h d) :
    t%2=0 ∧ GoodPoint (K.at t) := by
  obtain ⟨eq,g,lim⟩ := s
  have odd : (3^h*d)%16=3 ∨ ((3^h*d)%4=1 ∧ 3≤h) := by
    rcases g with ⟨p,_⟩|⟨bs,e⟩
    · exact Or.inl p
    · exact Or.inr ⟨Q19C1.residue e,lim (Q19C1.residue e)⟩
  clear lim
  rw [residue] at eq
  have casesH : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ 7≤h := by omega
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl|hi
  · exact ⟨by omega,point 0 32 t (by omega) (by decide +kernel)⟩
  · exact ⟨by omega,point 46 64 t (by omega) (by decide +kernel)⟩
  · rcases odd with o|o
    · exact ⟨by omega,point 98 128 t (by omega) (by decide +kernel)⟩
    · exact ⟨by omega,point 18 32 t (by omega) (by decide +kernel)⟩
  · rcases odd with o|o
    · exact ⟨by omega,point 90 128 t (by omega) (by decide +kernel)⟩
    · exact ⟨by omega,point 58 64 t (by omega) (by decide +kernel)⟩
  · rcases odd with o|o
    · exact ⟨by omega,point 42 128 t (by omega) (by decide +kernel)⟩
    · exact ⟨by omega,point 106 128 t (by omega) (by decide +kernel)⟩
  · exact ⟨by omega,point 10 128 t (by omega) (by decide +kernel)⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.pow_add,Nat.mul_assoc] at eq
    exact ⟨by omega,point 74 128 t (by omega) (by decide +kernel)⟩

theorem bridge (t : Nat) (g : Guard t) (get : Get (org t)) :
    Converges ((yp j).at t) → Converges (target.at t) := by
  obtain ⟨h,d,hh,s⟩ := g
  obtain ⟨ev,ok⟩ := admitPoint hh s
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨w,rfl⟩ : ∃ w, t=2*w := ⟨t/2,by omega⟩
  obtain ⟨e,ex,_⟩ := s
  have p := pay _ ok get
  have f := shift_meet (twice (yp j)) 8 (xp (twice K)) 0 (by decide +kernel) w
  have l := shift_meet (yp (twice K)) 5 low 0 (by decide +kernel) w
  have r := shift_meet ⟨27*low.a+26,27*low.d⟩ 0 (twice target) 3 (by decide +kernel) w
  rw [xp_at,atTwo,atTwo] at f
  rw [yp_at,atTwo] at l
  rw [atTwo,show (Prog.mk (27*low.a+26) (27*low.d)).at w=27*low.at w+26 by dsimp [Prog.at,low];omega] at r
  have eq : low.at w+1=2^n*(3*d) := by
    rw [Nat.pow_add,Nat.mul_assoc] at e
    rw [show 2^n*(3*d)=3*(2^n*d) by ac_rfl]
    dsimp [low,z,Prog.at] at e ⊢
    omega
  rw [Nat.pow_add,Nat.pow_one,show 3*3^n*d=3^n*(3*d) by ac_rfl] at ex
  have core : Converges (low.at w) → Converges (27*low.at w+26) := by
    rcases ex with ⟨a,b⟩|⟨bs,hb⟩
    · exact Q19Pre.ladder _ _ _ eq (by omega) b
    · exact Q19C1.normalize _ _ _ eq hb
  exact fun a => r (core (l (p (f a))))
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



theorem separate (t : Nat) (e : Extra t) : ¬Q19Pre.Guard t ∧ ¬Q19C1.Guard t := by
  obtain ⟨_,ne⟩ := e
  constructor
  · rintro ⟨w,_,_,eq,_⟩; unfold Q19Pre.T at eq;omega
  · rintro ⟨w,_,_,_,eq,_⟩; unfold Q19Pre.T at eq;omega

theorem novel {t h d : Nat} (hh : 1≤h) (lt : h<7) (s : Stage t h d) : Extra t := by
  refine ⟨⟨h,d,hh,s⟩,?_⟩
  obtain ⟨eq,g,_⟩ := s
  rw [residue] at eq
  have p : 3^h*d%4=3 ∨ 3^h*d%4=1 := by
    rcases g with ⟨f,_⟩|⟨_,f⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Q19C1.residue f)
  have casesH : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases casesH with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem liftCRT (h L r : Nat) :
    ∃ t, ∀ v, ∃ d k, z.at (t+2^(h+L)*v)=2^h*d ∧ 3^h*d=r+2^L*k := by
  obtain ⟨a,d,ea⟩ := solve z.a z.d 0 h (by decide)
  have ha (i : Nat) := line ea i
  simp only [Nat.zero_add] at ha
  obtain ⟨b,k,e⟩ := solve (3^h*d) (3^h*z.d) r L (oddmul (odd3 _) (by decide))
  refine ⟨a+2^h*b,fun v => ?_⟩
  let i := b+2^L*v
  refine ⟨d+z.d*i,k+3^h*z.d*v,?_,?_⟩
  · rw [Nat.pow_add,Nat.mul_assoc, Nat.add_assoc,← Nat.mul_add]
    exact ha i
  · rw [Nat.mul_add,← Nat.mul_assoc (3^h) z.d]
    exact line e v

def Ladder (c n R : Nat) := ∃ b, 9*c=11+16*4^n*b ∧ (3^n*b)%64=R

theorem ladderExit {c n R : Nat} (ok : ReverseQ64.Terminal R) (g : Ladder c n R) :
    c%16=3 ∧ ReverseAdaptiveQ64.Terminal (3*c) := by
  obtain ⟨b,e,r⟩ := g
  rw [Nat.mul_assoc] at e
  have p : c%16=3 := by omega
  refine ⟨p,Or.inr ⟨(3*c)/4,by omega,(3*c)/16,n,b,by omega,by omega,?_⟩⟩
  unfold ReverseQ64.Terminal at ok ⊢
  rw [r]
  have hr : R<64 := by omega
  rw [Nat.mod_eq_of_lt hr] at ok
  exact ok

private theorem ladderClass (n R : Nat) (lt : R<64) :
    ∃ c, ∀ v, Ladder (c+2^(10+2*n)*v) n R := by
  obtain ⟨a,d,ea⟩ := solve 0 9 11 (4+2*n) (by decide)
  rw [Nat.zero_add,Nat.pow_add,Nat.pow_mul] at ea
  change 9*a=11+16*4^n*d at ea
  obtain ⟨b,k,eb⟩ := solve (3^n*d) (3^n*9) R 6 (oddmul (odd3 _) (by decide))
  let M := 16*4^n
  refine ⟨a+M*b,fun v => ?_⟩
  have period : 2^(10+2*n)=M*64 := by
    rw [show 10+2*n=4+2*n+6 by omega,Nat.pow_add,Nat.pow_add 2 4,Nat.pow_mul]
  let i := b+64*v
  refine ⟨d+9*i,?_,?_⟩
  · rw [period,Nat.mul_assoc M, Nat.add_assoc,← Nat.mul_add]
    have eq := line (A:=0) (D:=9) (x:=a) (r:=11) (m:=M) (v:=d) (by rw [Nat.zero_add];exact ea) i
    rw [Nat.zero_add] at eq
    exact eq
  · have eq : 3^n*d+3^n*9*i=R+64*(k+3^n*9*v) := line eb v
    rw [Nat.mul_add,← Nat.mul_assoc (3^n) 9,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem allHeights (h n R : Nat) (hh : 1≤h) (ok : ReverseQ64.Terminal R) (lt : R<64) :
    ∃ t, ∀ v, ∃ d, Stage (t+2^(h+(10+2*n))*v) h d ∧ Ladder (3^h*d) n R ∧
      Guard (t+2^(h+(10+2*n))*v) := by
  obtain ⟨c,f⟩ := ladderClass n R lt
  obtain ⟨t,g⟩ := liftCRT h (10+2*n) c
  refine ⟨t,fun v => ?_⟩
  obtain ⟨d,k,e,ek⟩ := g v
  have l : Ladder (3^h*d) n R := by rw [ek];exact f k
  have p := ladderExit ok l
  have st : Stage (t+2^(h+(10+2*n))*v) h d := ⟨e,Or.inl p,by have := p.1;omega⟩
  exact ⟨d,st,l,h,d,hh,st⟩

open QAutomaton
theorem allC1 (h : Nat) (hh : 3≤h) (bs : List Bool) (ok : Q19C1.Accepted bs) :
    ∃ t, ∀ v, ∃ d, Stage (t+2^(h+(Q19C1.word bs).length)*v) h d ∧
      Guard (t+2^(h+(Q19C1.word bs).length)*v) := by
  obtain ⟨r,_,track⟩ := cylinder (Q19C1.word bs) Q19C1.start 0 1 26 27 (by decide) (by decide)
  obtain ⟨t,g⟩ := liftCRT h (Q19C1.word bs).length (1+r)
  refine ⟨t,fun v => ?_⟩
  obtain ⟨d,k,e,ek⟩ := g v
  have tr := (track (r+2^(Q19C1.word bs).length*k)).mpr ⟨k,rfl⟩
  rw [Nat.one_mul,Nat.zero_add,Nat.add_comm 26] at tr
  rw [Nat.add_assoc] at ek
  have st : Stage (t+2^(h+(Q19C1.word bs).length)*v) h d :=
    ⟨e,Or.inr ⟨bs,_,ek,tr,ok⟩,fun _ => hh⟩
  exact ⟨d,st,h,d,by omega,st⟩

theorem firstPre (v : Nat) : Extra (416+2048*v) := by
  let d := 1140899402043563326328571374032540474673+1024*z.d*v
  have l : Ladder (3^1*d) 0 2 := by
    refine ⟨(27*d-11)/16,?_,?_⟩ <;> dsimp [d,z] <;> omega
  have f := ladderExit (Or.inl (by decide)) l
  exact novel (h:=1) (d:=d) (by decide) (by decide) ⟨by dsimp [d,z,Prog.at];omega,Or.inl f,by have := f.1;omega⟩

theorem firstC1 : ∃ t, ∀ v, Extra (t+131072*v) := by
  obtain ⟨t,g⟩ := allC1 3 (by decide) _ Q19C1.path1
  refine ⟨t,fun v => ?_⟩
  obtain ⟨d,s,_⟩ := g v
  exact novel (by decide) (by decide) s
end Q19All
