import SignaturePort
namespace ShadowGap
open TerrasClock VecinosResiduals GapSkewFast103 Frontier2047HostPartition
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open ShadowSignature (lib y Data odds sig padding price baseLine)
open Rest28Shadow34 (a ad m)
open Rest28Triple (Get)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def C (s : Int) : Nat := 3*s.toNat
def D (s : Int) : Nat := 5*s.toNat+(-s).toNat

theorem scale (s : Int) : 2*(C s:Int)-(D s:Int)=s ∧ 3^C s ≤ (2:Nat)^D s := by
  constructor
  · unfold C D
    omega
  · unfold C D
    rw [Nat.pow_add 2,Nat.pow_mul,Nat.pow_mul]
    have le : (3^3)^s.toNat ≤ (2^5)^s.toNat := Nat.pow_le_pow_left (by decide) _
    exact Nat.le_trans le (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

theorem align {x z l r c d : Nat} (hl : orbit x l=1) (hr : orbit z r=1)
    (e : sig z r=sig x l-2*(c:Int)+(d:Int)) :
    ∃ R, ∀ t : Nat,
      orbit (x+2^(R+d)*t) (R+d)=orbit (z+3^c*(2^R*t)) R := by
  unfold sig at e
  let a := odds z r+c-odds x l
  let b := odds x l-(odds z r+c)
  have clocks : r+2*b+d=l+2*a := by unfold a b; omega
  have counts : odds x l+a=odds z r+b+c := by unfold a b; omega
  refine ⟨r+2*b,?_⟩
  intro t
  rw [clocks,padding hl,show 3^c*(2^(r+2*b)*t)=2^(r+2*b)*(3^c*t) by ac_rfl,
      padding hr,counts,Nat.pow_add 3 (odds z r+b) c,Nat.mul_assoc]

theorem extend {x z c d R : Nat}
    (h : ∀ t : Nat, orbit (x+2^(R+d)*t) (R+d)=orbit (z+3^c*(2^R*t)) R)
    {k : Nat} (hk : R≤k) (t : Nat) :
    Converges (x+2^(k+d)*t) ↔ Converges (z+3^c*(2^k*t)) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show R+v+d=R+d+v by omega,Nat.pow_add 2 (R+d) v,Nat.pow_add 2 R v,
      Nat.mul_assoc (2^(R+d)),Nat.mul_assoc (2^R)]
  exact (converges_shift _ (R+d)).symm.trans
    ((iff_of_eq (congrArg Converges (h (2^v*t)))).trans (converges_shift _ R))

def j (n c k t : Nat) := lib.at n+3^c*(2^k*(9*t))
def Joins (r n c d k : Nat) := ∀ t,
  (Converges (y r (k+d) t) ↔ Converges (3*j n c k t+2)) ∧
  (Converges (3*y r (k+d) t-2) ↔ Converges (27*j n c k t+20))

structure Gap (r n l₁ r₁ l₂ r₂ : Nat) : Prop where
  left : orbit (1+9*r) l₁=1
  entry : orbit (3*lib.at n+2) r₁=1
  right : orbit (3*(1+9*r)-2) l₂=1
  exit : orbit (27*lib.at n+20) r₂=1
  balance : sig (27*lib.at n+20) r₂ - sig (3*lib.at n+2) r₁ =
    sig (3*(1+9*r)-2) l₂ - sig (1+9*r) l₁ - 2

def diff (r n l₁ r₁ : Nat) := sig (1+9*r) l₁-2-sig (3*lib.at n+2) r₁

theorem joins {r n l₁ r₁ l₂ r₂ : Nat} (g : Gap r n l₁ r₁ l₂ r₂)
    {c d : Nat} (bal : 2*(c:Int)-(d:Int)=diff r n l₁ r₁) :
    ∃ k, 12≤k ∧ Joins r n c d k := by
  unfold diff at bal
  have gap := g.balance
  obtain ⟨L,hL⟩ := align (c:=c+1) (d:=d) g.left g.entry (by omega)
  obtain ⟨R,hR⟩ := align (c:=c+2) (d:=d) g.right g.exit (by omega)
  let k := max 12 (max L R)
  refine ⟨k,Nat.le_max_left _ _,?_⟩
  intro t
  have a1 := extend hL (show L≤k from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (9*t)
  have a2 := extend hR (show R≤k from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (3*(9*t))
  have ex : 3*j n c k t+2=3*lib.at n+2+3^(c+1)*(2^k*(9*t)) := by
    unfold j
    rw [Nat.mul_add,Nat.pow_succ',Nat.mul_assoc 3]
    omega
  have ey : 27*j n c k t+20=27*lib.at n+20+3^(c+2)*(2^k*(3*(9*t))) := by
    unfold j
    rw [Nat.mul_add,show 3^(c+2)*(2^k*(3*(9*t)))=27*(3^c*(2^k*(9*t))) by
      rw [Nat.pow_add 3 c 2,show (27:Nat)=3^2*3 by decide]; ac_rfl]
    omega
  have ev : 3*y r (k+d) t-2=3*(1+9*r)-2+2^(k+d)*(3*(9*t)) := by
    unfold y
    rw [show 2^(k+d)*(3*(9*t))=3*(2^(k+d)*(9*t)) by ac_rfl]
    omega
  rw [ex,ey,ev]
  exact ⟨a1,a2⟩

theorem library {k : Nat} (hk : 12≤k) (n c t : Nat) :
    ∃ i, j n c k t=lib.at i := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨n+3^c*2^v*3*t,?_⟩
  unfold j
  dsimp only [lib,Prog.at]
  rw [Nat.pow_add,Nat.mul_add 12288,Nat.add_assoc]
  congr 1
  rw [show (12288:Nat)=2^12*3 by decide,show (9:Nat)=3*3 by decide]
  ac_rfl


theorem bound {r n c d k t : Nat} (hn : n<1024) (hd : 3^c≤2^d) :
    j n c k t ≤ 12582859+y r (k+d) t := by
  have inc : 3^c*(2^k*(9*t)) ≤ 2^(k+d)*(9*t) := by
    rw [Nat.add_comm k d,Nat.pow_add, Nat.mul_assoc (2^d)]
    exact Nat.mul_le_mul_right _ hd
  have hh : lib.at n ≤ 12582859 := by dsimp [lib,Prog.at];omega
  unfold j y
  omega

theorem paid {w r n c d k t : Nat} (hn : n<1024) (hd : 3^c≤2^d) (hk : 12≤k)
    (hy : y r (k+d) t ≤ m w) (get : Get (a+ad*w)) : Transfer (j n c k t) := by
  obtain ⟨i,e⟩ := library hk n c t
  have small : lib.at i ≤ 12582859+128*m w := by
    have := bound (r:=r) (k:=k) (t:=t) hn hd
    rw [← e]
    omega
  rw [e]
  exact ShadowHeights.pay (by decide +kernel) (price small)
    (by dsimp [lib,Prog.at]; omega) (by decide +kernel) get

theorem transfer {w H B r n c d k t : Nat} (data : Data w H B r (k+d) t)
    (hn : n<1024) (hd : 3^c≤2^d) (hk : 12≤k) (both : Joins r n c d k)
    (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨e,eq⟩ := data
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  have h := paid (w:=w) (r:=r) (t:=t) hn hd hk (by rw [← eq,e]; exact Nat.add_le_add_left le 1) get
  apply Rest28Triple.route w _ get
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [eq]
  exact fun g => (both t).2.mpr (h ((both t).1.mp g))

theorem selector {r n l₁ r₁ l₂ r₂ : Nat} (hn : n<1024) (g : Gap r n l₁ r₁ l₂ r₂) :
    let s := diff r n l₁ r₁
    let c := C s
    let d := D s
    3^c ≤ 2^d ∧ ∃ k, 12≤k ∧ Joins r n c d k ∧ ∀ H : Nat, ∃ w₀ : Nat, ∀ u : Nat,
      let w := w₀+4^H*2^(k+d)*u;
      (∃ B t, Data w H B r (k+d) t) ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
        (Get (a+ad*w) → Transfer (a+ad*w)) := by
  let s := diff r n l₁ r₁
  let d := D s
  obtain ⟨bal,hd⟩ := scale s
  obtain ⟨k,hk,pair⟩ := joins g bal
  refine ⟨hd,k,hk,pair,?_⟩
  intro H
  obtain ⟨w₀,t,L,_,p⟩ := baseLine H r (k+d)
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,e,eq⟩ := p u
  have dat : Data (w₀+4^H*2^(k+d)*u) H B r (k+d) (t+L*u) := ⟨e,eq⟩
  have f := Rest28Mixed.fresh (w₀+4^H*2^(k+d)*u)
  exact ⟨⟨B,_,dat⟩,f.1,f.2,transfer dat hn hd hk pair⟩
end ShadowGap
