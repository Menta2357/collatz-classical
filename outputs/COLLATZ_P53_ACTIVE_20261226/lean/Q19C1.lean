import Q19Pre
import QCylinder
namespace Q19C1
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z j target highZ sub subAt paid)
open Q19Pre (T d0 aux low price)
open QAutomaton
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def start : State := ⟨3,26⟩
def word (bs : List Bool) := false::false::bs
def Accepted (bs : List Bool) := run start (word bs)=hit
def End (c : Nat) (bs : List Bool) := ∃ x, c=1+x ∧ Tracks start x (27*x+26) (word bs) ∧ Accepted bs
def Guard (t : Nat) := ∃ w n d bs, t=T w ∧ d0.at w=2^n*d ∧ End (3^(n+7)*d) bs

theorem residue {c bs} (e : End c bs) : c%4=1 := by
  obtain ⟨x,rfl,g,_⟩ := e
  rw [word,Tracks,if_neg (by decide : ¬swap start false),Tracks] at g
  have a : x%2=0 := g.1
  have b : F x%2=0 := g.2.1
  unfold F at b
  simp only [TerrasClock.orbit,TerrasClock.shortcut,if_neg (by omega : ¬x%2=1)] at b
  omega

theorem terminal {v bs} (e : End (v+1) bs) :
    Converges v → Converges (27*v+26) := by
  obtain ⟨x,f,g,h⟩ := e
  have ex : x=v := by omega
  subst x
  have rel : Rel start v (27*v+26) := by
    change ((27*v+26:Nat):Int)=3^3*(v:Int)+26
    omega
  have eq := meet rel g h
  exact fun a => (converges_shift (27*v+26) (word bs).length).mp
    (eq ▸ (converges_shift v (word bs).length).mpr a)

theorem normalize (n v d : Nat) (eq : v+1=2^n*d) {bs} (g : End (3^n*d) bs) :
    Converges v → Converges (27*v+26) := by
  induction n generalizing v d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq g
    rw [←eq] at g
    exact terminal g
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq g
    rw [show 2^n*(2*d)=2*(2^n*d) by ac_rfl] at eq
    have core := ih (3*(v/2)+2) (3*d) (by rw [show 2^n*(3*d)=3*(2^n*d) by ac_rfl];omega) g
    have f := shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (v/2)
    have r := shift_meet ⟨80,81⟩ 0 ⟨53,54⟩ 1 (by decide +kernel) (v/2)
    dsimp [Prog.at] at f r
    rw [show 1+2*(v/2)=v by omega,show 2+3*(v/2)=3*(v/2)+2 by omega] at f
    rw [show 80+81*(v/2)=27*(3*(v/2)+2)+26 by omega,show 53+54*(v/2)=27*v+26 by omega] at r
    exact fun a => r (core (f a))
private theorem atRow (p : Prog) (w : Nat) : (Q19Pre.row p).at w=p.at (T w) := by
  dsimp [Q19Pre.row,Prog.at,T]
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]

theorem bridge (t : Nat) (h : Guard t) (get : Get (org t)) :
    Converges (yp j |>.at t) → Converges (target.at t) := by
  obtain ⟨w,n,d,bs,rfl,e,a⟩ := h
  have pay := ShadowHeights.pay (p:=aux) (by decide +kernel) (price w)
    (by dsimp [aux,Prog.at];omega) (by decide +kernel) get
  have f := shift_meet (Q19Pre.row (yp j)) 8 (xp aux) 0 (by decide +kernel) w
  have g := shift_meet (yp aux) 5 low 0 (by decide +kernel) w
  have r := shift_meet ⟨27*low.a+26,27*low.d⟩ 0 (Q19Pre.row target) 3 (by decide +kernel) w
  rw [atRow,xp_at] at f
  rw [yp_at] at g
  rw [atRow,show (Prog.mk (27*low.a+26) (27*low.d)).at w=27*low.at w+26 by dsimp [Prog.at,low,d0];omega] at r
  have eq : low.at w+1=2^(n+6)*(3*d) := by
    rw [Nat.pow_add,show 2^n*2^6*(3*d)=192*(2^n*d) by change 2^n*64*(3*d)=192*(2^n*d); rw [show 192=64*3 by decide];ac_rfl,←e]
    dsimp [low,d0,Prog.at];omega
  have k := normalize _ _ _ eq (bs:=bs)
  rw [show 3^(n+6)*(3*d)=3^(n+7)*d by rw [Nat.pow_succ 3 (n+6),Nat.mul_assoc]] at k
  exact fun c => r (k a (g (pay (f c))))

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



theorem separate (t : Nat) (g : Guard t) : ¬Q19Pre.Guard t := by
  obtain ⟨w,n,d,bs,rfl,e,f⟩ := g
  have r := residue f
  rintro ⟨v,m,b,et,h,hb,_⟩
  have vw : v=w := by unfold T at et;omega
  subst v
  have odd (k a : Nat) (p : (3^k*a)%4=1 ∨ (3^k*a)%4=3) : a%2=1 := by
    have e : (3^k*a)%2=1 := by omega
    rwa [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at e
  have od := odd _ _ (Or.inl r)
  have ob := odd _ _ (Or.inr hb)
  have le (i j x y : Nat) (a : x%2=1) (b : 2^i*x=2^j*y) : i≤j → j≤i := by
    intro l
    apply Classical.byContradiction; intro hn
    obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
    rw [ek,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at b
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) b
    omega
  have eq := e.symm.trans h
  have a : n=m := by
    rcases Nat.le_total n m with l|l
    · exact Nat.le_antisymm l (le _ _ _ _ od eq l)
    · exact Nat.le_antisymm (le _ _ _ _ ob eq.symm l) l
  subst m
  have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) eq
  subst b
  omega

theorem crt (n : Nat) (bs : List Bool) (ok : Accepted bs) :
    ∃ t, ∀ v, Guard (t+2^(7+(n+(word bs).length))*v) := by
  obtain ⟨r,_,track⟩ := cylinder (word bs) start 0 1 26 27 (by decide) (by decide)
  obtain ⟨a,d,ea⟩ := solve d0.a d0.d 0 n (by decide)
  have ha (i : Nat) := line ea i
  simp only [Nat.zero_add] at ha
  let L := 3^(n+7)
  let P := 2^(word bs).length
  obtain ⟨b,k,e⟩ := solve (L*d) (L*d0.d) (1+r) (word bs).length (oddmul (odd3 _) (by decide))
  refine ⟨T (a+2^n*b),fun v => ?_⟩
  let i := b+P*v
  let j := k+L*d0.d*v
  refine ⟨a+2^n*i,n,d+d0.d*i,bs,?_,ha i,r+P*j,?_,?_,ok⟩
  · rw [Nat.pow_add 2 7,Nat.pow_add 2 n]
    unfold T i P
    change 74+128*(a+2^n*b)+128*(2^n*2^(word bs).length)*v=_
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  · have eq : L*d+L*d0.d*i=1+r+P*j := line e v
    change L*(d+d0.d*i)=_
    rw [Nat.mul_add L,← Nat.mul_assoc L,eq,Nat.add_assoc]
  · have g := (track (r+P*j)).mpr ⟨j,rfl⟩
    rw [Nat.one_mul,Nat.zero_add,Nat.add_comm 26] at g
    exact g
theorem path1 : Accepted [false,false,true,true,false,true,false,false,true,true,false,true] := by unfold Accepted; decide +kernel
theorem path5 : Accepted [true,false,true,true,true,true,true,true,true,false,false,false,false,true] := by unfold Accepted; decide +kernel
theorem path13 : Accepted [true,true,true,true,true,false,true,false,false,true,false,true] := by unfold Accepted; decide +kernel
end Q19C1
