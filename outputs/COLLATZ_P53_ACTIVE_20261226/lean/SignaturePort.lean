import SignatureCore
import K16Iff
namespace ShadowSignature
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






def lib : Prog := ⟨12235,12288⟩
def y (r k t : Nat) := (1+9*r)+2^k*(9*t)
def j (n D k t : Nat) := lib.at n+2^D*(2^k*(9*t))

theorem library {k : Nat} (hk : 12≤k) (n D t : Nat) :
    ∃ i, j n D k t=lib.at i := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨n+2^D*2^v*3*t,?_⟩
  unfold j
  dsimp only [lib,Prog.at]
  rw [Nat.pow_add,Nat.mul_add 12288,Nat.add_assoc]
  congr 1
  rw [show (12288:Nat)=2^12*3 by decide,show (9:Nat)=3*3 by decide]
  ac_rfl

private theorem floorWt (ss : List AutoRank.Sector) (x : Nat) : 1≤AutoRank.wt ss x := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.le_trans ih (Nat.le_max_right _ _)


theorem price {w i : Nat} (small : lib.at i ≤ 12582859+128*m w) :
    NewDown (a+ad*w) (lib.at i) := by
  have high : AutoRank.high weights522 lib.a lib.d=1 := by decide +kernel
  have hj : AutoRank.wt weights522 (lib.at i) ≤ 1 :=
    Nat.le_trans (AutoRank.upper weights522 lib.a lib.d i) (Nat.le_of_eq high)
  have low := Nat.mul_le_mul_right (2*(a+ad*w)+1) (floorWt weights522 (a+ad*w))
  have hi := Nat.mul_le_mul_right (2*lib.at i+1) hj
  have big : 1000*(m w+8)<a+ad*w := by unfold a ad m; omega
  have large : 12582859<m w := by unfold m; omega
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at low hi
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 low))
  clear low hi high hj
  omega

theorem paid {w r n D k t : Nat} (hn : n<1024) (hd : 2^D≤128) (hk : 12≤k)
    (hy : y r k t ≤ m w) (get : Get (a+ad*w)) : Transfer (j n D k t) := by
  obtain ⟨i,e⟩ := library hk n D t
  have small : lib.at i ≤ 12582859+128*m w := by
    have le : 2^k*(9*t) ≤ m w := Nat.le_trans (Nat.le_add_left _ _) hy
    rw [← e]
    apply Nat.add_le_add _ (Nat.mul_le_mul hd le)
    dsimp only [lib,Prog.at]
    omega
  rw [e]
  exact ShadowHeights.pay (by decide +kernel) (price small)
    (by dsimp [lib,Prog.at]; omega) (by decide +kernel) get

def Joins (r n D k : Nat) := ∀ t,
  (Converges (y r k t) ↔ Converges (3*j n D k t+2)) ∧
  (Converges (3*y r k t-2) ↔ Converges (27*j n D k t+20))

theorem joins {r n D l₁ r₁ l₂ r₂ : Nat}
    (fx : Fits (1+9*r) (3*lib.at n+2) l₁ r₁ 1 D)
    (fy : Fits (3*(1+9*r)-2) (27*lib.at n+20) l₂ r₂ 2 D) :
    ∃ k, 12≤k ∧ Joins r n D k := by
  obtain ⟨L,hL⟩ := align fx
  obtain ⟨R,hR⟩ := align fy
  let k := max 12 (max L R)
  refine ⟨k,Nat.le_max_left _ _,?_⟩
  intro t
  have a1 := extend hL (show L≤k from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (9*t)
  have a2 := extend hR (show R≤k from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (3*(9*t))
  have ex : 3*j n D k t+2=3*lib.at n+2+2^D*(3^1*(2^k*(9*t))) := by
    unfold j
    rw [Nat.mul_add,Nat.pow_one,show 2^D*(3*(2^k*(9*t)))=3*(2^D*(2^k*(9*t))) by ac_rfl]
    omega
  have ey : 27*j n D k t+20=27*lib.at n+20+2^D*(3^2*(2^k*(3*(9*t)))) := by
    unfold j
    rw [Nat.mul_add,show 2^D*(3^2*(2^k*(3*(9*t))))=27*(2^D*(2^k*(9*t))) by
      rw [show (27:Nat)=3^2*3 by decide]; ac_rfl]
    omega
  have ev : 3*y r k t-2=3*(1+9*r)-2+2^k*(3*(9*t)) := by
    unfold y
    rw [show 2^k*(3*(9*t))=3*(2^k*(9*t)) by ac_rfl]
    omega
  rw [ex,ey,ev]
  exact ⟨a1,a2⟩

def Data (w H B r k t : Nat) := m w=1+4^H*B ∧ 1+3^H*B=y r k t

theorem transfer {w H B r n D k t : Nat} (d : Data w H B r k t)
    (hn : n<1024) (hd : 2^D≤128) (hk : 12≤k) (both : Joins r n D k)
    (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨e,eq⟩ := d
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  have h := paid (w:=w) (r:=r) (t:=t) hn hd hk (by rw [← eq,e]; exact Nat.add_le_add_left le 1) get
  apply Rest28Triple.route w _ get
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [eq]
  exact fun g => (both t).2.mpr (h ((both t).1.mp g))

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



private theorem yline (v l z r k : Nat) (eq : v+l=r+2^k*z) :
    1+(9*v+9*l)=y r k z := by
  unfold y
  rw [show 2^k*(9*z)=9*(2^k*z) by ac_rfl]
  omega

theorem baseLine (H r k : Nat) :
    ∃ w₀ t L : Nat, L%2=1 ∧ ∀ u : Nat, ∃ B, m (w₀+4^H*2^k*u)=1+4^H*B ∧
       1+3^H*B=y r k (t+L*u) := by
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*H) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^H*b at E
  have hb : 9 ∣ b := cancel H b (by unfold D at E; omega)
  obtain ⟨b₀,rfl⟩ := hb
  let D₀ := 2153693963075557766310747
  let L := 3^H*D₀
  have hl : L%2=1 := oddmul (odd3 H) (by decide +kernel)
  obtain ⟨v,t,ev⟩ := solve (3^H*b₀) L r k hl
  refine ⟨x+4^H*v,t,L,hl,?_⟩
  intro u
  let j := v+2^k*u
  refine ⟨9*b₀+D*j,?_,?_⟩
  · rw [show x+4^H*v+4^H*2^k*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,Nat.mul_assoc (4^H) (2^k)]]
    exact line E j
  · have eq : 3^H*b₀+L*j=r+2^k*(t+L*u) := line ev u
    rw [Nat.mul_add (3^H),show 3^H*(9*b₀)=9*(3^H*b₀) by ac_rfl,
      show 3^H*(D*j)=9*(L*j) by unfold L; rw [show D=9*D₀ by decide]; ac_rfl]
    exact yline _ _ _ _ _ eq




theorem selector {r n D l₁ r₁ l₂ r₂ : Nat} (hn : n<1024) (hd : 2^D≤128)
    (fx : Fits (1+9*r) (3*lib.at n+2) l₁ r₁ 1 D)
    (fy : Fits (3*(1+9*r)-2) (27*lib.at n+20) l₂ r₂ 2 D) :
    ∃ k, 12≤k ∧ Joins r n D k ∧ ∀ H : Nat, ∃ w₀ : Nat, ∀ u : Nat,
      let w := w₀+4^H*2^k*u;
      (∃ B t, Data w H B r k t) ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
        (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨k,hk,pair⟩ := joins fx fy
  refine ⟨k,hk,pair,?_⟩
  intro H
  obtain ⟨w₀,t,L,_,d⟩ := baseLine H r k
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,e,eq⟩ := d u
  have g : Data (w₀+4^H*2^k*u) H B r k (t+L*u) := ⟨e,eq⟩
  have f := Rest28Mixed.fresh (w₀+4^H*2^k*u)
  exact ⟨⟨B,_,g⟩,f.1,f.2,transfer g hn hd hk pair⟩

end ShadowSignature
