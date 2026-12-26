import Q19H3Select
namespace Q19PairHeight
open TerrasClock
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z target highZ)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384


def T (v : Nat) := 2+8*v
def left : Prog := ⟨64881790702747194899806568579492216997,
                     184552649072141716781794491390137475072⟩
def right : Prog := ⟨9*left.a+6,9*left.d⟩
def d : Prog := ⟨1924594133394478559650023945900464933,
                  5474401089420219382077155933569751763⟩
def low : Prog := ⟨27*d.a-1,27*d.d⟩
def high : Prog := ⟨729*d.a-1,729*d.d⟩
def slice (p : Prog) : Prog := ⟨p.at 2,p.d*8⟩


def Hit (c : Nat) := orbit (c-1) 16 = orbit (27*c-1) 16
instance (c : Nat) : Decidable (Hit c) := by unfold Hit; infer_instance
def Stage (t h m : Nat) := 3≤h ∧ z.at t=2^h*m ∧ m%2=1 ∧ Hit (3^h*m)
def Guard (t : Nat) := ∃ h m, Stage t h m

theorem height (t : Nat) : t%8=2 ↔ z.at t%8=0 := by
  dsimp [z,Prog.at]
  rw [Nat.add_mod,Nat.mul_mod]
  have lt := Nat.mod_lt t (by decide : 0<8)
  omega

theorem shape (v : Nat) : z.at (T v)=8*d.at v ∧ 
    243*left.at v+865=8192*d.at v ∧ right.at v=9*left.at v+6 ∧
    low.at v=27*d.at v-1 ∧ high.at v=729*d.at v-1 := by
  dsimp [T,z,d,left,right,low,high,Prog.at];omega

theorem phase (v : Nat) : left.at v%2048=165 ∧ right.at v%2048=1491 := by
  dsimp [left,right,Prog.at];omega

private theorem price (p : Prog) (v : Nat)
    (ok : AutoRank.check weights522 ⟨Q19Second.A+Q19Second.D*2,Q19Second.D*8,p.a,p.d⟩=true) :
    NewDown (org (T v)) (p.at v) := by
  let A := Q19Second.A+Q19Second.D*2
  let D := Q19Second.D*8
  rw [show org (T v)=A+D*v by
    unfold org Q19Mask.org Q19Mask.w u T A D Q19Second.A Q19Second.D Q19Mask.A
      Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
    omega]
  exact AutoRank.sound weights522 ⟨A,D,p.a,p.d⟩ ok v

theorem down (v : Nat) : NewDown (org (T v)) (left.at v) ∧ NewDown (org (T v)) (right.at v) :=
  ⟨price left v (by decide +kernel),price right v (by decide +kernel)⟩

theorem paid (v : Nat) (get : Get (org (T v))) :
    Transfer (left.at v) ∧ Transfer (right.at v) := by
  obtain ⟨p,q⟩ := phase v
  exact ⟨Q19Exact.payExact (p:=left) (w:=v) (by decide +kernel) (by decide +kernel)
    (down v).1 (by omega) (by decide +kernel) get,
    Q19Exact.payExact (p:=right) (w:=v) (by decide +kernel) (by decide +kernel)
    (down v).2 (by omega) (by decide +kernel) get⟩

private theorem atSlice (p : Prog) (v : Nat) : (slice p).at v=p.at (T v) := by
  simp only [slice,Prog.at,T,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem center (v : Nat) : Y (left.at v)=X (right.at v) := by
  dsimp [Y,X,left,right,Prog.at];omega


-- Independent of the terminal: the two smaller transfers work at every input of height at least three.
theorem pair (v : Nat) (get : Get (org (T v))) :
    Converges (d.at v) → Converges (low.at v) := by
  obtain ⟨p,q⟩ := paid v get
  have a := shift_meet d 0 (xp left) 13 (by decide +kernel) v
  have l := shift_meet (yp right) 13 low 0 (by decide +kernel) v
  rw [xp_at] at a
  rw [yp_at] at l
  intro start
  have mid := p (a start)
  rw [center] at mid
  exact l (q mid)

theorem normalize (n v d : Nat) (eq : v+1=2^n*d) (g : Hit (3^n*d)) :
    Converges v → Converges (27*v+26) := by
  induction n generalizing v d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq g
    rw [←eq] at g
    unfold Hit at g
    rw [Nat.add_sub_cancel,show 27*(v+1)-1=27*v+26 by omega] at g
    intro start
    have q := (converges_shift v 16).mpr start
    rw [g] at q
    exact (converges_shift _ 16).mp q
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

theorem bridge (v n m : Nat) (eq : d.at v=2^n*m)
    (h : Hit (3^(3+n)*m)) (get : Get (org (T v))) :
    Converges (x.at (T v)) → Converges (target.at (T v)) := by
  have f := shift_meet x 2 z 0 (by decide +kernel) (T v)
  have g := shift_meet (slice z) 3 d 0 (by decide +kernel) v
  have r := shift_meet high 0 (slice highZ) 3 (by decide +kernel) v
  have b := shift_meet highZ 0 target 2 (by decide +kernel) (T v)
  rw [atSlice] at g r
  have e : (low.at v)+1=2^n*(27*m) := by
    rw [show 2^n*(27*m)=27*(2^n*m) by ac_rfl,←eq]
    dsimp [low,d,Prog.at];omega
  rw [show 3^(3+n)*m=3^n*(27*m) by rw [Nat.pow_add];change 27*3^n*m=_;ac_rfl] at h
  have k := normalize n (low.at v) (27*m) e h
  rw [show 27*low.at v+26=high.at v by dsimp [high,low,d,Prog.at];omega] at k
  exact fun a => b (r (k (pair v get (g (f a)))))

theorem transfer (t : Nat) (g : Guard t) (get : Get (org t)) : Transfer (org t) := by
  obtain ⟨h,m,hh,e,_,hit⟩ := g
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [Nat.pow_add,Nat.mul_assoc] at e
  change z.at t=8*(2^n*m) at e
  have p := (height t).mpr (by rw [e,Nat.mul_mod_right])
  obtain ⟨v,rfl⟩ : ∃ v, t=T v := ⟨t/8,by unfold T;omega⟩
  have eq := (shape v).1
  apply Q19Last.transfer_of_bridge _ get
  exact bridge v n m (by omega) hit get

theorem result (t : Nat) (g : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t g⟩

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


theorem terminal8439 (k : Nat) : Hit (8439+16384*k) := by
  have eq := meet_sound ⟨8438,16384⟩ 14 ⟨227852,442368⟩ 14 (by decide +kernel) k
  dsimp only [Prog.at] at eq
  unfold Hit
  rw [show 8439+16384*k-1=8438+16384*k by omega,
      show 27*(8439+16384*k)-1=227852+442368*k by omega,
      show 16=14+2 by decide,orbit_add,orbit_add (227852+442368*k),eq]

theorem crt (h : Nat) (hh : 3≤h) :
    ∃ t, ∀ v, ∃ m, Stage (t+2^(h+14)*v) h m ∧ 3^h*m%16384=8439 := by
  obtain ⟨t,g⟩ := liftCRT h 14 8439
  refine ⟨t, fun v => ?_⟩
  obtain ⟨m,k,e,f⟩ := g v
  change 3^h*m=8439+16384*k at f
  have odd : m%2=1 := by
    have p : 3^h*m%2=1 := by omega
    rw [Nat.mul_mod,odd3, Nat.one_mul,Nat.mod_mod] at p
    exact p
  exact ⟨m,⟨hh,e,odd,by rw [f];exact terminal8439 k⟩,by omega⟩

theorem allHeights (h : Nat) (hh : 3≤h) :
    ∃ t, ∀ v, Guard (t+2^(h+14)*v) := by
  obtain ⟨t,g⟩ := crt h hh
  refine ⟨t,fun v => ?_⟩
  obtain ⟨m,p,_⟩ := g v
  exact ⟨h,m,p⟩

theorem four (v : Nat) : Guard (213658+262144*v) ∧ ¬Q19H3Select.Guard (213658+262144*v) := by
  let m := 73103377244639596757847126770896630399687+89692587449060874355952122815606812884992*v
  have e : 3^4*m=8439+16384*((3^4*m)/16384) := by dsimp [m];omega
  refine ⟨⟨4,m,by decide,?_,?_,?_⟩,?_⟩
  · dsimp [m,z,Prog.at];omega
  · dsimp [m];omega
  · rw [e];exact terminal8439 _
  · intro p;have := p.1;omega
end Q19PairHeight
