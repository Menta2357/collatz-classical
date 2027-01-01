import ShadowVal3
import K16Iff
namespace ShadowChange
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





def p : Prog := ⟨1818571,9*2^104⟩
def y : Prog := ⟨568,9*2^99⟩
def target : Prog := ⟨1702,27*2^99⟩
def Data (w H B t : Nat) := m w=1+4^H*B ∧ 1+3^H*B=y.at t
def Guard (w : Nat) := ∃ H B t, Data w H B t
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem shape (t : Nat) : y.at t=64*(9+9*2^93*t)-8 ∧
    p.at t=1818571+32*(y.at t-568) ∧ p.at t%2048=1995 := by
  dsimp only [p,y,Prog.at]
  omega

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
  have small : p.at n ≤ 1818571+32*y.at n := by dsimp [p,y,Prog.at]; omega
  have large : 1818571<m w := by unfold m; omega
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at low hi
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 low))
  clear low hi high hj
  omega




theorem paid (w n : Nat) (h : y.at n ≤ m w) (get : Get (a+ad*w)) : Transfer (p.at n) :=
  ShadowHeights.pay (by decide +kernel) (price w n h)
    (by dsimp [p,Prog.at]; omega) (by decide +kernel) get

set_option maxHeartbeats 8000000
theorem link (w n : Nat) (h : y.at n ≤ m w) (get : Get (a+ad*w)) :
    Converges (y.at n) → Converges (3*y.at n-2) := by
  have j := paid w n h get
  have e := shift_meet y 99 (xp p) 104 (by decide +kernel) n
  have f := shift_meet (yp p) 77 target 72 (by decide +kernel) n
  rw [xp_at] at e
  rw [yp_at] at f
  rw [show 3*y.at n-2=target.at n by dsimp [target,y,Prog.at]; omega]
  exact fun v => f (j (e v))

theorem bridge {w H B t : Nat} (d : Data w H B t)
    (get : Get (a+ad*w)) : Converges (m w) → Converges (3*m w-2) := by
  obtain ⟨e,eq⟩ := d
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [eq]
  exact link w t (by rw [← eq,e]; exact Nat.add_le_add_left le 1) get

theorem transfer {w : Nat} (g : Guard w) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨H,B,t,d⟩ := g
  apply Rest28Triple.route w _ get
  exact bridge d get

theorem fresh (w : Nat) : LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) :=
  Rest28Mixed.fresh w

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


private theorem yline (v l z : Nat) (eq : v+1+l=64+2^99*z) :
    1+(9*v+9*l)=y.at z := by dsimp only [y,Prog.at]; omega

theorem baseLine (H : Nat) :
    ∃ w₀ t L : Nat, L%2=1 ∧ ∀ u : Nat, ∃ B, m (w₀+4^H*2^99*u)=1+4^H*B ∧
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
  obtain ⟨v,t,ev⟩ := solve (3^H*b₀+1) L (64) 99 hl
  refine ⟨x+4^H*v,t,L,hl,?_⟩
  intro u
  let j := v+2^99*u
  refine ⟨9*b₀+D*j,?_,?_⟩
  · rw [show x+4^H*v+4^H*2^99*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,Nat.mul_assoc (4^H) (2^99)]]
    exact line E j
  · have eq : 3^H*b₀+1+L*j=64+2^99*(t+L*u) := line ev u
    rw [Nat.mul_add (3^H),show 3^H*(9*b₀)=9*(3^H*b₀) by ac_rfl,
      show 3^H*(D*j)=9*(L*j) by unfold L; rw [show D=9*D₀ by decide]; ac_rfl]
    exact yline _ _ _ eq



theorem allHeights (H : Nat) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*2^99*u;
      Guard w ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
      (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,t,L,_,d⟩ := baseLine H
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,e,eq⟩ := d u
  have g : Guard (w₀+4^H*2^99*u) := ⟨H,B,t+L*u,e,eq⟩
  have f := fresh (w₀+4^H*2^99*u)
  exact ⟨g,f.1,f.2,transfer g⟩

theorem separate {i : Nat} (g : Extra i) : ¬ShadowVal3.Extra i := by
  obtain ⟨w,⟨H,B,t,e,eq⟩,rfl⟩ := g
  rintro ⟨v,⟨J,D,z,⟨f,ef⟩,_⟩,ev⟩
  have ew : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel ev)
  subst v
  dsimp only [y,ShadowVal3.y,Prog.at] at eq ef
  have st := (Rest28Odd.anchors (s:=71+9*2^96*t) (t:=647+73728*z)
    e (by omega) (by omega) f (by omega) (by omega)).2.2
  omega

end ShadowChange
