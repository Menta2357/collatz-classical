import SignatureChain
namespace Productive
open TerrasClock VecinosResiduals GapSkewFast103 Frontier2047HostPartition
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open ShadowSignature (lib y Data sig baseLine)
open ShadowGap (C D j)
open Rest28Shadow34 (a ad m)
open Rest28Triple (Get)
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

open ShadowChain (Seed total point score endpoints inc)
open ShadowSignature (odds padding)

def clock (x z l r c : Nat) := r+2*(odds x l-(odds z r+c))

theorem align {x z l r c d : Nat} (hl : orbit x l=1) (hr : orbit z r=1)
    (e : sig z r=sig x l-2*(c:Int)+(d:Int)) :
    let R := clock x z l r c; ∀ t : Nat,
      orbit (x+2^(R+d)*t) (R+d)=orbit (z+3^c*(2^R*t)) R := by
  unfold sig at e
  let a := odds z r+c-odds x l
  let b := odds x l-(odds z r+c)
  have clocks : r+2*b+d=l+2*a := by unfold a b; omega
  have counts : odds x l+a=odds z r+b+c := by unfold a b; omega
  change ∀ t, orbit (x+2^(r+2*b+d)*t) (r+2*b+d)=orbit (z+3^c*(2^(r+2*b)*t)) (r+2*b)
  intro t
  rw [clocks,padding hl,show 3^c*(2^(r+2*b)*t)=2^(r+2*b)*(3^c*t) by ac_rfl,
      padding hr,counts,Nat.pow_add 3 (odds z r+b) c,Nat.mul_assoc]

theorem link {x z l r i d b f : Nat} (hx : orbit x l=1) (hz : orbit z r=1)
    (e : sig z r=sig x l-2*(b:Int)+(f:Int)) :
    ∀ k ≥ clock x z l r b + d + f, ∀ t, Converges (point x i d k t) ↔ Converges (point z (i+b) (d+f) k t) := by
  let R := clock x z l r b
  have h := align hx hz e
  intro k hk t
  have E := ShadowGap.extend h (show R≤k-(d+f) by omega) (3^i*(9*t))
  rw [show k-(d+f)+f=k-d by omega] at E
  unfold point
  rw [Nat.pow_add 3 i b,
      show 3^i*(2^(k-d)*(9*t))=2^(k-d)*(3^i*(9*t)) by ac_rfl,
      show 3^i*3^b*(2^(k-(d+f))*(9*t))=3^b*(2^(k-(d+f))*(3^i*(9*t))) by ac_rfl]
  exact E

theorem adjust {i d : Nat} (cap : 3^i ≤ 27*2^d) (s : Int) :
    let b := C s+12; let f := D s+24; 2*(b:Int)-(f:Int)=s ∧ 3^(i+b) ≤ (2:Nat)^(d+f) := by
  obtain ⟨e,le⟩ := ShadowGap.scale s
  dsimp only
  refine ⟨by omega,?_⟩
  rw [Nat.pow_add 3 i,Nat.pow_add 3 (C s),Nat.pow_add 2 d,Nat.pow_add 2 (D s)]
  refine Nat.le_trans (Nat.mul_le_mul cap (Nat.mul_le_mul_right _ le)) ?_
  rw [show 27*2^d*(2^D s*3^12)=2^d*(2^D s*(27*3^12)) by ac_rfl]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))


-- Every clock and reserve is computed from data, before using any transfer.
def budget (z r : Nat) : List Seed → Nat → Nat → Nat → Nat → Nat
  | [], x,l,i,d => clock z x r l (i-1)+d
  | p::ps, x,l,i,d =>
    let s := sig x l - sig (3*lib.at p.n+2) p.l - 2
    let b := C s+12
    let f := D s+24
    max (clock x (3*lib.at p.n+2) l p.l (b+1)+d+f)
      (max (d+f+12) (budget z r ps (27*lib.at p.n+20) p.r (i+b+3) (d+f)))

theorem chain (ps : List Seed) {x z l r i d : Nat} (hx : orbit x l=1) (hz : orbit z r=1)
    (cap : 3^i ≤ 27*2^d) (start : ps=[] → 1≤i)
    (goal : score x l i d + total ps = score z r 1 0) :
    ∀ k ≥ budget z r ps x l i d, ∀ t w : Nat, 2^k*(9*t) ≤ m w → Get (a+ad*w) →
      Converges (point x i d k t) → Converges (point z 1 0 k t) := by
  induction ps generalizing x l i d with
  | nil =>
    have hi := start rfl
    rw [total] at goal
    unfold score at goal
    have h := link (i:=1) (d:=0) (b:=i-1) (f:=d) hz hx (by omega)
    rw [show 1+(i-1)=i by omega,Nat.zero_add] at h
    rw [budget]
    exact fun k hk t _ _ _ => (h k hk t).mpr
  | cons p ps ih =>
    let s := sig x l - sig (3*lib.at p.n+2) p.l - 2
    let b := C s+12
    let f := D s+24
    have e : 2*(b:Int)-(f:Int)=sig x l - sig (3*lib.at p.n+2) p.l - 2 := (adjust cap s).1
    have le : 3^(i+b) ≤ 2^(d+f) := (adjust cap s).2
    have h := link (i:=i) (d:=d) (b:=b+1) (f:=f) hx p.hitX (by omega)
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
    have tail := ih p.hitY (i:=c+3) (d:=d+f) cap' (by intro;omega) next
    intro k hk t w ht get cv
    rw [budget] at hk
    have hlink : clock x (3*lib.at p.n+2) l p.l (b+1)+d+f ≤ k :=
      Nat.le_trans (Nat.le_max_left _ _) hk
    have hres : d+f+12 ≤ k := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hk)
    have htail : budget z r ps (27*lib.at p.n+20) p.r (c+3) (d+f) ≤ k :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hk)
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
    apply tail k htail t w ht get
    have hx' := (h k hlink t).mp cv
    have ends := endpoints p c (d+f) k t
    rw [ends.2]
    apply leaf
    change Converges (3*j p.n c (k-(d+f)) t+2)
    rw [← ends.1]
    exact hx'


def precision (r l f : Nat) (ps : List Seed) :=
  budget (3*(1+9*r)-2) f ps (1+9*r) l 0 0

def Cert (r l f k : Nat) (ps : List Seed) : Prop :=
  orbit (1+9*r) l=1 ∧ orbit (3*(1+9*r)-2) f=1 ∧ ps≠[] ∧
  sig (1+9*r) l + total ps = sig (3*(1+9*r)-2) f + 2 ∧ precision r l f ps ≤ k

def Guard (w : Nat) := ∃ r l f k ps H B t, Cert r l f k ps ∧ 0<t ∧ Data w H B r k t

theorem transfer {w : Nat} (g : Guard w) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨r,l,f,k,ps,H,B,v,⟨left,right,ne,bal,hk⟩,_,e,eq⟩ := g
  have h := chain ps (i:=0) (d:=0) left right (by decide)
    (fun bad => (ne bad).elim) (by unfold score;omega)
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

theorem allHeights {r l f k : Nat} {ps : List Seed} (cert : Cert r l f k ps) (H : Nat) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*2^k*(u+1);
      (∃ B t, 0<t ∧ Data w H B r k t) ∧ Guard w ∧ LiveNow (a+ad*w) ∧
      ¬K17FirstTwo.Candidate (a+ad*w) ∧ (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,t,L,odd,b⟩ := baseLine H r k
  refine ⟨w₀,?_⟩
  intro u
  let w := w₀+4^H*2^k*(u+1)
  obtain ⟨B,e,eq⟩ := b (u+1)
  have pos : 0<t+L*(u+1) := by rw [Nat.mul_succ];omega
  have g : Guard w := ⟨r,l,f,k,ps,H,B,_,cert,pos,e,eq⟩
  have fresh := Rest28Mixed.fresh w
  exact ⟨⟨B,_,pos,e,eq⟩,g,fresh.1,fresh.2,transfer g⟩

def first : Seed := ⟨1,75,83,by decide,by decide +kernel,by decide +kernel⟩
def second : Seed := ⟨501,156,94,by decide,by decide +kernel,by decide +kernel⟩

theorem bound41 : precision 5439551 151 97 [first,second] = 249 := by decide +kernel

theorem cert41 : Cert 5439551 151 97 249 [first,second] := by
  exact ⟨by decide +kernel,by decide +kernel,by simp,by decide +kernel,Nat.le_of_eq bound41⟩

end Productive
