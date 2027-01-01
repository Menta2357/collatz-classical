import ShadowHeights
import K16Iff
namespace ShadowSister
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768



open Rest28Shadow34 (a ad m)

open Rest28Triple (Get)


-- Only odd multiples of the primitive 2^43 step occur in the sister.
def p : Prog := ⟨3*2^43-53,3*2^44⟩
def y : Prog := ⟨9*2^37-8,9*2^38⟩
def target : Prog := ⟨3*(9*2^37-8)-2,3*(9*2^38)⟩
def q : Prog := ⟨1270932914162,2541865828329⟩
def leftQ : Prog := ⟨9*q.a+2,9*q.d⟩

private theorem floorWt (ss : List AutoRank.Sector) (x : Nat) : 1≤AutoRank.wt ss x := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem price (w n : Nat) (h : y.at n ≤ m w) : NewDown (a+ad*w) (p.at n) := by
  have high : AutoRank.high weights522 p.a p.d=1 := by decide +kernel
  have hj : AutoRank.wt weights522 (p.at n) ≤ 1 :=
    Nat.le_trans (AutoRank.upper weights522 p.a p.d n) (Nat.le_of_eq high)
  have low := Nat.mul_le_mul_right (2*(a+ad*w)+1) (floorWt weights522 (a+ad*w))
  have hi := Nat.mul_le_mul_right (2*p.at n+1) hj
  have big : 1000*(m w+8)<a+ad*w := by unfold a ad m; omega
  have small : 3*p.at n ≤ 64*(y.at n+8) := by dsimp [p,y,Prog.at]; omega
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at low hi
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 low))
  clear low hi high hj
  omega


theorem link (w n : Nat) (h : y.at n ≤ m w) (g : ReverseQ64.GoodQ (q.at n))
    (get : Get (a+ad*w)) : Converges (y.at n) → Converges (3*y.at n-2) := by
  have j : Transfer (p.at n) := ShadowHeights.pay (by decide +kernel) (price w n h)
    (by dsimp [p,Prog.at]; omega) (by decide +kernel) get
  have e := shift_meet y 6 (xp p) 12 (by decide +kernel) n
  have f := shift_meet (yp p) 44 leftQ 0 (by decide +kernel) n
  have r := shift_meet q 0 target 38 (by decide +kernel) n
  rw [xp_at] at e
  rw [yp_at,show leftQ.at n=9*q.at n+2 by dsimp [leftQ,q,Prog.at]; omega] at f
  rw [show 3*y.at n-2=target.at n by dsimp [target,y,Prog.at]; omega]
  exact fun v => r (ReverseQ64.bridge _ g (f (j (e v))))

def Domain (w H B t : Nat) : Prop :=
  m w=1+4^H*B ∧ 1+3^H*B=y.at t ∧ ReverseQ64.GoodQ (q.at t)
def Guard (w : Nat) := ∃ H B t, Domain w H B t
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem transfer {w : Nat} (g : Guard w) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨H,B,t,e,eq,gq⟩ := g
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  apply Rest28Triple.route w _ get
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [eq]
  exact link w t (by rw [← eq,e]; exact Nat.add_le_add_left le 1) gq get

theorem apart {w : Nat} (g : Guard w) {J K C : Nat} (hk : 30≤K)
    (old : ShadowHeights.Domain w J K C) : False := by
  obtain ⟨H,B,t,e,eq,_⟩ := g
  obtain ⟨f,bit⟩ := old
  obtain ⟨v,hv⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 38≤K+8 by omega)) bit
  dsimp only [y,Prog.at] at eq
  have st := (Rest28Odd.anchors (s:=154618822655+309237645312*t) (t:=34359738368*v-1)
    e (by omega) (by omega) f (by omega) (by omega)).2.2
  omega

theorem disjoint {i : Nat} (g : Extra i) : ¬ShadowHeights.Extra i ∧ ¬ShadowPort.Extra i := by
  obtain ⟨w,h,rfl⟩ := g
  constructor
  · rintro ⟨v,⟨J,K,C,_,hk,d⟩,eq⟩
    have ew : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq)
    subst v
    exact apart h hk d
  · rintro ⟨u,eq⟩
    have ew : w=ShadowPort.W u := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq)
    rw [ew] at h
    apply apart (J:=0) (K:=30) (C:=m (ShadowPort.W u)-1) h (by decide)
    have z := ShadowPort.corridor u
    have pos : 0<m (ShadowPort.W u) := by unfold m; omega
    unfold ShadowHeights.Domain
    simp only [Nat.pow_zero,Nat.one_mul]
    exact ⟨by omega,Nat.dvd_of_mod_eq_zero (by rw [show m (ShadowPort.W u)-1+9=m (ShadowPort.W u)+8 by omega]; exact z)⟩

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


private theorem cancel (H B : Nat) (h : 9 ∣ 4^H*B) : 9 ∣ B := by
  induction H with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using h
  | succ H ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    apply ih
    omega


def T (n : Nat) := 4^(n+1)*64
def Select (n r t : Nat) := ∃ d : Nat, 3*q.at t=2+4^(n+1)*d ∧ (3^n*d)%64=r%64

theorem good {n r t : Nat} (hr : ReverseQ64.Terminal r) (g : Select n r t) :
    ReverseQ64.GoodQ (q.at t) := by
  obtain ⟨d,e,ed⟩ := g
  rw [Nat.pow_succ',Nat.mul_assoc] at e
  have term : ReverseQ64.Terminal (3^n*d) := by
    unfold ReverseQ64.Terminal at hr ⊢
    rw [← ed] at hr
    exact hr
  exact ⟨q.at t/4,n,d,by omega,by omega,term⟩

private theorem qline (t D i : Nat) :
    3*q.at (t+D*i)=2+(3812798742484+7625597484987*t+(7625597484987*D)*i) := by
  dsimp only [q,Prog.at]
  rw [Nat.mul_assoc 7625597484987 D]
  omega

set_option maxHeartbeats 450000
theorem selectLine (n r t D : Nat) (hd : D%2=1) :
    ∃ x : Nat, ∀ u, Select n r (t+D*(x+T n*u)) := by
  obtain ⟨b,v,eb⟩ := solve 0 (3^n) r 6 (odd3 n)
  rw [Nat.zero_add] at eb
  let L := 7625597484987*D
  obtain ⟨x,k,ex⟩ := solve (3812798742484+7625597484987*t) L (4^(n+1)*b)
    (2*(n+1)+6) (oddmul (by decide) hd)
  rw [Nat.pow_add 2 (2*(n+1)) 6,Nat.pow_mul] at ex
  change 3812798742484+7625597484987*t+L*x=4^(n+1)*b+T n*k at ex
  refine ⟨x,?_⟩
  intro u
  let z := k+L*u
  refine ⟨b+64*z,?_,?_⟩
  · have eq := line ex u
    change 3812798742484+7625597484987*t+L*(x+T n*u)=4^(n+1)*b+T n*z at eq
    rw [qline t D (x+T n*u),eq,
        Nat.mul_add (4^(n+1)),← Nat.mul_assoc (4^(n+1)) 64 z]
    rfl
  · rw [Nat.mul_add,eb,show 3^n*(64*z)=64*(3^n*z) by ac_rfl]
    change (r+64*v+64*(3^n*z))%64=r%64
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]


private theorem yline (v l z : Nat) (eq : v+1+l=2^37+2^38*z) :
    1+(9*v+9*l)=y.at z := by dsimp only [y,Prog.at]; omega

theorem baseLine (H : Nat) :
    ∃ w₀ t L : Nat, L%2=1 ∧ ∀ u : Nat, ∃ B, m (w₀+4^H*2^38*u)=1+4^H*B ∧
       1+3^H*B=y.at (t+L*u) := by
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*H) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^H*b at E
  have hb : 9 ∣ b := cancel H b (by unfold D at E; omega)
  obtain ⟨b₀,rfl⟩ := hb
  let D₀ := 2153693963075557766310747
  let L := 3^H*D₀
  have hl : L%2=1 := oddmul (odd3 H) (by decide +kernel)
  obtain ⟨v,t,ev⟩ := solve (3^H*b₀+1) L (2^37) 38 hl
  refine ⟨x+4^H*v,t,L,hl,?_⟩
  intro u
  let j := v+2^38*u
  refine ⟨9*b₀+D*j,?_,?_⟩
  · rw [show x+4^H*v+4^H*2^38*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,Nat.mul_assoc (4^H) (2^38)]]
    exact line E j
  · have eq : 3^H*b₀+1+L*j=2^37+2^38*(t+L*u) := line ev u
    rw [Nat.mul_add (3^H),show 3^H*(9*b₀)=9*(3^H*b₀) by ac_rfl,
      show 3^H*(D*j)=9*(L*j) by unfold L; rw [show D=9*D₀ by decide]; ac_rfl]
    exact yline _ _ _ eq

theorem crt (H n r : Nat) (hr : ReverseQ64.Terminal r) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B t, Domain (w₀+4^H*2^38*T n*u) H B t ∧ Select n r t := by
  obtain ⟨w,t,L,hl,base⟩ := baseLine H
  obtain ⟨x,sx⟩ := selectLine n r t L hl
  refine ⟨w+4^H*2^38*x,?_⟩
  intro u
  obtain ⟨B,e,eq⟩ := base (x+T n*u)
  rw [Nat.add_assoc w, Nat.mul_assoc (4^H*2^38) (T n),← Nat.mul_add]
  exact ⟨B,_,⟨e,eq,good hr (sx u)⟩,sx u⟩

theorem allHeights (H n r : Nat) (hr : ReverseQ64.Terminal r) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*2^38*T n*u;
      (∃ B t, Domain w H B t ∧ Select n r t) ∧ LiveNow (a+ad*w) ∧
      ¬K17FirstTwo.Candidate (a+ad*w) ∧ (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,pw⟩ := crt H n r hr
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,t,h,sel⟩ := pw u
  have f := Rest28Mixed.fresh (w₀+4^H*2^38*T n*u)
  exact ⟨⟨B,t,h,sel⟩,f.1,f.2,transfer ⟨H,B,t,h⟩⟩

end ShadowSister
