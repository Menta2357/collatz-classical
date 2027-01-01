import TailH200Gap12ForwardEvenV2
namespace DyadicAffineExact
def M (L : Nat) := 2^L
def inv3 (L : Nat) := if M L%3=1 then (2*M L+1)/3 else (M L+1)/3
theorem twoPow (L : Nat) : M L%3=1 ∨ M L%3=2 := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold M at *
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with H|H <;> rw [H] <;> decide
theorem inv3Ok (L : Nat) (h : 0<L) : (3*inv3 L)%M L=1 := by
  have H : 1<M L := by
    unfold M
    have := Nat.pow_lt_pow_right (a:=2) (by decide) h
    simpa using this
  rcases twoPow L with H1|H2
  · have E : 3*((2*M L+1)/3)=2*M L+1 := by omega
    unfold inv3
    rw [if_pos H1,E,show 2*M L+1=1+2*M L by omega,Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt H
  · have E : 3*((M L+1)/3)=M L+1 := by omega
    unfold inv3
    rw [if_neg (by omega : M L%3≠1),E,Nat.add_mod_left]
    exact Nat.mod_eq_of_lt H
theorem invPow (L e : Nat) (h : 0<L) : (3^e*(inv3 L)^e)%M L=1 := by
  have hm : 1<M L := by
    unfold M
    have := Nat.pow_lt_pow_right (a:=2) (by decide) h
    simpa using this
  rw [← Nat.mul_pow,Nat.pow_mod,inv3Ok L h,Nat.one_pow,Nat.mod_eq_of_lt hm]

def solve (m cInv base target : Nat) :=
  ((m+target%m-base%m)*cInv)%m

theorem solveOk (m c cInv base target : Nat) (hm : 1<m)
    (hi : c*cInv%m=1) :
    (base+c*solve m cInv base target)%m=target%m := by
  let bias := m+target%m-base%m
  have hb : base%m<m := Nat.mod_lt _ (by omega)
  have ht : target%m<m := Nat.mod_lt _ (by omega)
  have e : base%m+bias=m+target%m := by unfold bias;omega
  have G : (c*solve m cInv base target)%m=bias%m := by
    unfold solve
    change (c*((bias*cInv)%m))%m=bias%m
    rw [Nat.mul_mod_mod,show c*(bias*cInv)=bias*(c*cInv) by ac_rfl,Nat.mul_mod,hi,Nat.mul_one,Nat.mod_mod]
  rw [Nat.add_mod,G,Nat.add_mod_mod,e,Nat.add_mod_left,Nat.mod_mod]

theorem solvePow (L e base target : Nat) (h : 0<L) :
    (base+3^e*solve (M L) ((inv3 L)^e) base target)%M L=target%M L := by
  have H : 1<M L := by
    unfold M
    have := Nat.pow_lt_pow_right (a:=2) (by decide) h
    simpa using this
  exact solveOk _ _ _ _ _ H (invPow L e h)

-- Two exact dyadic congruences force a prescribed odd-run height,
-- irrespective of the affine base or the exponent of 3 in its stride.
def selectJ (k : Nat) := solve (M (k+1)) ((inv3 (k+1))^10) 3819 (M k)
def selectT (k e base : Nat) :=
  solve (16*M (k+1)) ((inv3 (k+5))^e) base (1+16*selectJ k)

theorem exactHeight (k e base extra : Nat) :
    ∃ j d, base+3^e*(selectT k e base+16*M (k+1)*extra)=1+16*j ∧
      3819+59049*j=2^k*d ∧ d%2=1 ∧ 0<d := by
  have Mpos : 0<M (k+1) := Nat.pow_pos (by decide)
  have hm : M (k+1)=2*M k := by unfold M;rw [Nat.pow_succ']
  have hM : 1<M (k+1) := by
    unfold M
    have := Nat.pow_pos (n:=k) (by decide : 0<2)
    rw [Nat.pow_succ'];omega
  have jlt : selectJ k<M (k+1) := Nat.mod_lt _ Mpos
  have jmod : (3819+59049*selectJ k)%M (k+1)=M k := by
    have H := solvePow (k+1) 10 3819 (M k) (by omega)
    have hmk : M k<M (k+1) := by
      rw [hm]
      have hp : 0<M k := Nat.pow_pos (by decide)
      omega
    have he : M k%M (k+1)=M k := Nat.mod_eq_of_lt hmk
    rw [he] at H
    exact H
  have mEq : M (k+5)=16*M (k+1) := by unfold M; rw [show k+5=(k+1)+4 by omega,Nat.pow_add];ac_rfl
  have tmod : (base+3^e*selectT k e base)%(16*M (k+1))=1+16*selectJ k := by
    have H := solvePow (k+5) e base (1+16*selectJ k) (by omega)
    rw [mEq,Nat.mod_eq_of_lt (by omega : 1+16*selectJ k<16*M (k+1))] at H
    exact H
  let N := base+3^e*(selectT k e base+16*M (k+1)*extra)
  have Nmod : N%(16*M (k+1))=1+16*selectJ k := by
    unfold N
    rw [Nat.mul_add,← Nat.add_assoc,
      show 3^e*(16*M (k+1)*extra)=16*M (k+1)*(3^e*extra) by ac_rfl,
      Nat.add_mul_mod_self_left]
    exact tmod
  let v := N/(16*M (k+1))
  let j := selectJ k+M (k+1)*v
  have eqN : N=1+16*j := by
    have E := Nat.div_add_mod N (16*M (k+1))
    rw [Nmod] at E
    unfold j v
    rw [Nat.mul_add,← Nat.mul_assoc]
    omega
  have jmod' : (3819+59049*j)%M (k+1)=M k := by
    unfold j
    rw [Nat.mul_add,← Nat.add_assoc,show 59049*(M (k+1)*v)=M (k+1)*(59049*v) by ac_rfl,Nat.add_mul_mod_self_left]
    exact jmod
  let d := 2*((3819+59049*j)/M (k+1))+1
  have D := Nat.div_add_mod (3819+59049*j) (M (k+1))
  rw [jmod'] at D
  refine ⟨j,d,eqN,?_,by unfold d;omega,by unfold d;omega⟩
  calc
    _ = M (k+1)*((3819+59049*j)/M (k+1))+M k := D.symm
    _ = M k*d := by
      unfold d
      have K (m x : Nat) : 2*m*x+m=m*(2*x+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        congr 1
        ac_rfl
      rw [hm]
      exact K _ _
    _ = _ := rfl

theorem costWall (k d a i : Nat) (hk : 9≤k) (hd : 0<d)
    (ha : a≤3*(2^k*d)) (hi : 3^k*d≤12*(i+1)) : a≤i := by
  have growth (k : Nat) (hk : 9≤k) : 36*2^k<3^k := by
    obtain ⟨j,rfl⟩ : ∃ j,k=9+j := ⟨k-9,by omega⟩
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
    have L := Nat.pow_le_pow_left (by decide : 2≤3) j
    have H := Nat.mul_le_mul_left (36*2^9) L
    have P := Nat.mul_lt_mul_of_pos_right (by decide : 36*2^9<3^9) (show 0<(3:Nat)^j from Nat.pow_pos (by decide))
    exact Nat.lt_of_le_of_lt H P
  have G := Nat.mul_lt_mul_of_pos_right (growth k hk) hd
  have A := Nat.mul_le_mul_left 12 ha
  have E : 12*(3*(2^k*d))=36*2^k*d := by
    calc
      _ = (12*3)*(2^k*d) := by ac_rfl
      _ = _ := by rw [← Nat.mul_assoc]
  rw [E] at A
  omega
private theorem noLess (k l d e : Nat) (hd : d%2=1)
    (H : 2^k*d=2^l*e) : ¬ k<l := by
  intro hl
  obtain ⟨j,ej⟩ : ∃ j,l=k+1+j := ⟨l-k-1,by omega⟩
  rw [ej,show k+1+j=k+(1+j) by omega,Nat.pow_add,Nat.mul_assoc] at H
  have E := Nat.eq_of_mul_eq_mul_left (show 0<(2:Nat)^k from Nat.pow_pos (by decide)) H
  rw [Nat.pow_add,show (2:Nat)^1=2 by decide,Nat.mul_assoc] at E
  omega
theorem oddFactorUnique (k l d e : Nat) (hd : d%2=1) (he : e%2=1)
    (H : 2^k*d=2^l*e) : k=l ∧ d=e := by
  have h1 := noLess k l d e hd H
  have h2 := noLess l k e d he H.symm
  have eq : k=l := by omega
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (show 0<(2:Nat)^k from Nat.pow_pos (by decide)) H⟩
end DyadicAffineExact
namespace TailH200Gap12RankWall
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailH200Gap12RouterV4 (z zbase zStride zOrigin)
open TailH200Gap12FrontierV2 (origin slope t0)
open TailH200Common27Minus7V2 (evenA Port)
open TailH200Gap12ForwardEvenV2 (Forward5)
open DyadicAffineExact
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def chosen (h k extra : Nat) := selectT k (h+12) (zbase h)+16*M (k+1)*extra
theorem slopeEq (h : Nat) : slope h=3^(h+12) := by unfold slope;rw [Nat.pow_add]
theorem actualHeight (h k extra : Nat) :
    ∃ j d, z h (chosen h k extra)=1+16*j ∧
       3819+59049*j=2^k*d ∧ d%2=1 ∧ 0<d := by
  obtain ⟨j,d,H,E,od,dp⟩ := exactHeight k (h+12) (zbase h) extra
  refine ⟨j,d,?_,E,od,dp⟩
  rw [zStride,slopeEq]
  exact H
private theorem wallLocal (j d k i : Nat)
    (hk : 9≤k) (hd : 0<d) (E : 3819+59049*j=2^k*d)
    (H : 3^k*d≤12*(i+1)) :
    origin (1+16*j)≤i := by
  apply costWall k d _ i hk hd _ H
  unfold origin
  rw [←E]
  omega
theorem realWall (h k extra : Nat) (hk : 9≤k) :
    ∃ j d i, z h (chosen h k extra)=1+16*j ∧
       3819+59049*j=2^k*d ∧ d%2=1 ∧ 0<d ∧
       evenA h (t0 h+8192*chosen h k extra)≤i ∧
       (Transfer (TailH200TernaryZeroOne.last.at
          (2*TailH200ZeroCRTV2.J h 14 (t0 h+8192*chosen h k extra))) ↔ Transfer i) := by
  obtain ⟨j,d,H,E,od,dp⟩ := actualHeight h k extra
  let w := 2*j
  let u := 7636+59049*w
  obtain ⟨l,c,q,i,cp,oc,dc,eq,eqQ,qm,hbound,hiff⟩ :=
    TailH200Gap12ForwardEvenV2.allEven u (by unfold u w;omega) (by unfold u w;omega)
  have ex : u/2+1=3819+59049*j := by unfold u w;omega
  rw [ex,E] at eq
  obtain ⟨kl,cd⟩ := oddFactorUnique k l d c od oc eq
  rw [←kl,←cd] at hbound
  have B := wallLocal j d k i hk dp E hbound
  have O : evenA h (t0 h+8192*chosen h k extra)=origin (8*w+1) := by
    rw [zOrigin,H]
    congr 1
    unfold w
    omega
  have Eport := TailH200Gap12RouterV4.rowPort 1 w (by decide)
  change Port (origin (8*w+1)) ↔ (Converges (7636+59049*w)→Converges (22913+177147*w)) at Eport
  have R : 22913+177147*w=3*u+5 := by unfold u;omega
  rw [R] at Eport
  refine ⟨j,d,i,H,E,od,dp,?_,?_⟩
  · rw [O]
    have eqw : 8*w+1=1+16*j := by unfold w;omega
    rwa [eqw]
  · have T := TailH200Common27Minus7V2.complementPort h (t0 h+8192*chosen h k extra)
    rw [O] at T
    exact T.trans (Eport.trans hiff)
end TailH200Gap12RankWall
