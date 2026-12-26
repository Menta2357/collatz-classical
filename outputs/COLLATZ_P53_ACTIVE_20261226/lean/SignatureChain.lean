import SignatureGap
namespace ShadowChain
open TerrasClock VecinosResiduals GapSkewFast103 Frontier2047HostPartition
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open ShadowSignature (lib y Data sig baseLine)
open ShadowGap (C D j)
open Rest28Shadow34 (a ad m)
open Rest28Triple (Get)
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

structure Seed where
  n : Nat
  l : Nat
  r : Nat
  small : n<1024
  hitX : orbit (3*lib.at n+2) l=1
  hitY : orbit (27*lib.at n+20) r=1

def inc (p : Seed) : Int := sig (27*lib.at p.n+20) p.r - sig (3*lib.at p.n+2) p.l + 4
def neg : Seed := ⟨224,112,107,by decide,by decide +kernel,by decide +kernel⟩
def pos : Seed := ⟨32,114,117,by decide,by decide +kernel,by decide +kernel⟩

theorem units : inc neg = -1 ∧ inc pos = 1 := by decide +kernel

def total : List Seed → Int
  | [] => 0
  | p::ps => inc p + total ps

theorem copies (p : Seed) (n : Nat) : total (List.replicate n p) = (n:Int)*inc p := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.replicate_succ,total,ih,show ((n+1:Nat):Int)=(n:Int)+1 by omega,Int.add_mul,Int.one_mul,Int.add_comm]

theorem generate (z : Int) : ∃ p ps, inc p + total ps = z := by
  by_cases h : 0<z
  · refine ⟨pos,List.replicate (z-1).toNat pos,?_⟩
    rw [copies,units.2,Int.mul_one]
    omega
  by_cases h' : z<0
  · refine ⟨neg,List.replicate (-z-1).toNat neg,?_⟩
    rw [copies,units.1,Int.mul_neg,Int.mul_one]
    omega
  refine ⟨pos,[neg],?_⟩
  rw [total,total,units.1,units.2]
  omega

def point (x i d k t : Nat) := x+3^i*(2^(k-d)*(9*t))
def score (x l i d : Nat) : Int := sig x l + 2*(i:Int)-(d:Int)

theorem link {x z l r i d b f : Nat} (hx : orbit x l=1) (hz : orbit z r=1)
    (e : sig z r=sig x l-2*(b:Int)+(f:Int)) :
    ∃ K : Nat, ∀ k ≥ K, ∀ t, Converges (point x i d k t) ↔ Converges (point z (i+b) (d+f) k t) := by
  obtain ⟨R,h⟩ := ShadowGap.align hx hz e
  refine ⟨R+d+f,?_⟩
  intro k hk t
  have E := ShadowGap.extend h (show R≤k-(d+f) by omega) (3^i*(9*t))
  rw [show k-(d+f)+f=k-d by omega] at E
  unfold point
  rw [Nat.pow_add 3 i b,
      show 3^i*(2^(k-d)*(9*t))=2^(k-d)*(3^i*(9*t)) by ac_rfl,
      show 3^i*3^b*(2^(k-(d+f))*(9*t))=3^b*(2^(k-(d+f))*(3^i*(9*t))) by ac_rfl]
  exact E

-- A constant reserve absorbs the 27 from Y at every step.
theorem adjust {i d : Nat} (cap : 3^i ≤ 27*2^d) (s : Int) :
    ∃ b f : Nat, 2*(b:Int)-(f:Int)=s ∧ 3^(i+b) ≤ (2:Nat)^(d+f) := by
  obtain ⟨e,le⟩ := ShadowGap.scale s
  refine ⟨C s+12, D s+24,by omega,?_⟩
  rw [Nat.pow_add 3 i,Nat.pow_add 3 (C s),Nat.pow_add 2 d,Nat.pow_add 2 (D s)]
  refine Nat.le_trans (Nat.mul_le_mul cap (Nat.mul_le_mul_right _ le)) ?_
  rw [show 27*2^d*(2^D s*3^12)=2^d*(2^D s*(27*3^12)) by ac_rfl]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))

theorem endpoints (p : Seed) (c d k t : Nat) :
    point (3*lib.at p.n+2) (c+1) d k t = 3*j p.n c (k-d) t+2 ∧
    point (27*lib.at p.n+20) (c+3) d k t = 27*j p.n c (k-d) t+20 := by
  unfold point j
  rw [Nat.pow_add 3 c 1,Nat.pow_add 3 c 3,Nat.mul_add 3 (lib.at p.n),
      Nat.mul_add 27 (lib.at p.n),Nat.mul_comm (3^c) (3^1),Nat.mul_comm (3^c) (3^3),
      Nat.mul_assoc (3^1),Nat.mul_assoc (3^3)]
  omega

-- Carry only the current affine state. Each leaf uses the original Get.
theorem chain (ps : List Seed) {x z l r i d : Nat} (hx : orbit x l=1) (hz : orbit z r=1)
    (cap : 3^i ≤ 27*2^d) (start : ps=[] → 1≤i)
    (goal : score x l i d + total ps = score z r 1 0) :
    ∃ K : Nat, ∀ k ≥ K, ∀ t w : Nat, 2^k*(9*t) ≤ m w → Get (a+ad*w) →
      Converges (point x i d k t) → Converges (point z 1 0 k t) := by
  induction ps generalizing x l i d with
  | nil =>
    have hi := start rfl
    rw [total] at goal
    unfold score at goal
    obtain ⟨K,h⟩ := link (i:=1) (d:=0) (b:=i-1) (f:=d) hz hx (by omega)
    rw [show 1+(i-1)=i by omega,Nat.zero_add] at h
    exact ⟨K,fun k hk t _ _ _ => (h k hk t).mpr⟩
  | cons p ps ih =>
    obtain ⟨b,f,e,le⟩ := adjust cap (sig x l - sig (3*lib.at p.n+2) p.l - 2)
    obtain ⟨K,h⟩ := link (i:=i) (d:=d) (b:=b+1) (f:=f) hx p.hitX (by omega)
    let c := i+b
    have next : score (27*lib.at p.n+20) p.r (c+3) (d+f) + total ps = score z r 1 0 := by
      rw [total] at goal
      unfold inc at goal
      unfold score at goal ⊢
      unfold c
      omega
    have cap' : 3^(c+3) ≤ 27*2^(d+f) := by
      rw [Nat.pow_add 3 c 3,Nat.mul_comm]
      exact Nat.mul_le_mul_left 27 le
    obtain ⟨L,tail⟩ := ih p.hitY (i:=c+3) (d:=d+f) cap' (by intro;omega) next
    refine ⟨K+L+d+f+12,?_⟩
    intro k hk t w ht get cv
    have incBound : 3^c ≤ 2^(d+f) := le
    have leaf : Transfer (j p.n c (k-(d+f)) t) := by
      obtain ⟨q,eq⟩ := ShadowGap.library (show 12≤k-(d+f) by omega) p.n c t
      have hi : lib.at q ≤ 12582859+128*m w := by
        have hn := p.small
        have base : lib.at p.n ≤ 12582859 := by dsimp [lib,Prog.at];omega
        have hs : 3^c*(2^(k-(d+f))*(9*t)) ≤ 2^k*(9*t) := by
          refine Nat.le_trans (Nat.mul_le_mul_right _ incBound) (Nat.le_of_eq ?_)
          rw [← Nat.mul_assoc,← Nat.pow_add,show d+f+(k-(d+f))=k by omega]
        rw [← eq]
        unfold j
        omega
      rw [eq]
      exact ShadowHeights.pay (by decide +kernel) (ShadowSignature.price hi)
        (by dsimp [lib,Prog.at]; omega) (by decide +kernel) get
    apply tail k (by omega) t w ht get
    have hx' := (h k (by omega) t).mp cv
    have ends := endpoints p c (d+f) k t
    rw [ends.2]
    apply leaf
    change Converges (3*j p.n c (k-(d+f)) t+2)
    rw [← ends.1]
    exact hx'

theorem selector {r l f : Nat} (left : orbit (1+9*r) l=1)
    (right : orbit (3*(1+9*r)-2) f=1) :
    ∃ K : Nat, ∀ k ≥ K, ∀ H : Nat, ∃ w₀ : Nat, ∀ u : Nat,
      let w := w₀+4^H*2^k*u;
      (∃ B t, Data w H B r k t) ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
        (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨p,ps,bal⟩ := generate (sig (3*(1+9*r)-2) f - sig (1+9*r) l + 2)
  obtain ⟨K,h⟩ := chain (p::ps) (i:=0) (d:=0) left right (by decide) (by simp)
    (by rw [total]; unfold score; omega)
  refine ⟨K,?_⟩
  intro k hk H
  obtain ⟨w₀,t,L,_,b⟩ := baseLine H r k
  refine ⟨w₀,?_⟩
  intro u
  let w := w₀+4^H*2^k*u
  let v := t+L*u
  obtain ⟨B,e,eq⟩ := b u
  have fresh := Rest28Mixed.fresh w
  refine ⟨⟨B,v,e,eq⟩,fresh.1,fresh.2,?_⟩
  intro get
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  have hy : y r k v ≤ m w := by rw [← eq,e];omega
  have cv := h k hk v w (Nat.le_trans (Nat.le_add_left _ _) hy) get
  apply Rest28Triple.route w _ get
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [eq]
  change Converges (y r k v) → Converges (3*y r k v-2)
  have ey : 3*y r k v-2=point (3*(1+9*r)-2) 1 0 k v := by
    unfold y point
    rw [Nat.sub_zero,Nat.pow_one,Nat.mul_add]
    omega
  rw [ey]
  simpa only [point,Nat.sub_zero,Nat.pow_zero,Nat.one_mul,y] using cv
end ShadowChain
