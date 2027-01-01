import Productive
import ShadowBarrier
namespace AnchorDecode
open TerrasClock CentralBridge PartitionK17
open Rest28Shadow34 (a ad m)
open ShadowSignature (sig odds lib Data y)
open ShadowGap (C D)
open ShadowChain (Seed total point score inc)
open Productive (clock budget Cert Guard)
set_option maxHeartbeats 4200000
set_option maxRecDepth 32768

theorem lower {x z l r c d : Nat} (e : sig z r=sig x l-2*(c:Int)+(d:Int)) :
    l≤clock x z l r c+d := by
  unfold sig at e
  unfold clock
  omega

theorem clocks (ps : List Seed) {x z l r i d : Nat}
    (cap : 3^i ≤ 27*2^d) (start : ps=[] → 1≤i)
    (goal : score x l i d + total ps = score z r 1 0) :
    r ≤ budget z r ps x l i d ∧
    (ps≠[] → l ≤ budget z r ps x l i d ∧ 36 ≤ budget z r ps x l i d) := by
  induction ps generalizing x l i d with
  | nil =>
    have hi := start rfl
    rw [total] at goal
    unfold score at goal
    rw [budget]
    exact ⟨lower (by omega),fun h => (h rfl).elim⟩
  | cons p ps ih =>
    let s := sig x l - sig (3*lib.at p.n+2) p.l - 2
    let b := C s+12
    let f := D s+24
    have e : 2*(b:Int)-(f:Int)=sig x l - sig (3*lib.at p.n+2) p.l - 2 := (Productive.adjust cap s).1
    have le : 3^(i+b) ≤ 2^(d+f) := (Productive.adjust cap s).2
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
    have tail := (ih (x:=27*lib.at p.n+20) (l:=p.r) (i:=c+3) (d:=d+f) cap' (by intro;omega) next).1
    have left : l ≤ clock x (3*lib.at p.n+2) l p.l (b+1)+f := lower (by omega)
    rw [budget]
    refine ⟨Nat.le_trans tail (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),?_⟩
    intro _
    have hl : l ≤ clock x (3*lib.at p.n+2) l p.l (b+1)+d+f := by omega
    have hr : 36 ≤ d+f+12 := by unfold f;omega
    exact ⟨Nat.le_trans hl (Nat.le_max_left _ _),
      Nat.le_trans hr (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))⟩

theorem limits {r l f k : Nat} {ps : List Seed} (cert : Cert r l f k ps) :
    l≤k ∧ f≤k ∧ 36≤k ∧ 1+9*r≤(2^k+2)/3 := by
  obtain ⟨_,hit,ne,bal,hk⟩ := cert
  have b := clocks ps (x:=1+9*r) (z:=3*(1+9*r)-2) (l:=l) (r:=f) (i:=0) (d:=0)
    (by decide) (fun bad => (ne bad).elim) (by unfold score;omega)
  have hf := Nat.le_trans b.1 hk
  have lo := ShadowBarrier.halves (3*(1+9*r)-2) f
  rw [hit,Nat.mul_one] at lo
  have up : 2^f≤2^k := Nat.pow_le_pow_right (by decide) hf
  exact ⟨Nat.le_trans (b.2 ne).1 hk,hf,Nat.le_trans (b.2 ne).2 hk,by omega⟩

def norm (w H : Nat) := 1+3^H*((m w-1)/4^H)
def anchor (w H k : Nat) := norm w H % (9*2^k)

theorem decode {w H B r k t l f : Nat} {ps : List Seed}
    (cert : Cert r l f k ps) (ht : 0<t) (data : Data w H B r k t) :
    4^H ∣ m w-1 ∧ norm w H=1+3^H*B ∧ 9*2^k≤norm w H-1 ∧
    anchor w H k=1+9*r ∧ (∃ i≤k, orbit (anchor w H k) i=1) ∧
    (∃ j≤k, orbit (3*anchor w H k-2) j=1) := by
  obtain ⟨hl,hf,_,sz⟩ := limits cert
  obtain ⟨e,eq⟩ := data
  have hm : m w-1=4^H*B := by omega
  have hn : norm w H=1+3^H*B := by
    unfold norm
    rw [hm,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  unfold y at eq
  rw [show 2^k*(9*t)=9*2^k*t by ac_rfl] at eq
  have bound : 1+9*r<9*2^k := by have hp : 0<2^k := Nat.pow_pos (by decide);omega
  have ha : anchor w H k=1+9*r := by
    unfold anchor
    rw [hn,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
  have lt := Nat.mul_le_mul_left (9*2^k) (show 1≤t from ht)
  rw [Nat.mul_one] at lt
  refine ⟨⟨B,hm⟩,hn,by omega,ha,⟨l,hl,?_⟩,⟨f,hf,?_⟩⟩
  · rw [ha];exact cert.1
  · rw [ha];exact cert.2.1

theorem unique {w H k B r t l f B' r' t' l' f' : Nat} {ps qs : List Seed}
    (c : Cert r l f k ps) (ht : 0<t) (d : Data w H B r k t)
    (c' : Cert r' l' f' k qs) (ht' : 0<t') (d' : Data w H B' r' k t') : r=r' := by
  have h := (decode c ht d).2.2.2.1
  have h' := (decode c' ht' d').2.2.2.1
  omega

theorem after12 {z f k : Nat} (hit : orbit z f=1) (hf : f≤k) (hk : 36≤k) :
    orbit z 12 ≤ 2^(k-12) := by
  by_cases early : f≤12
  · have h : orbit z 12≤2 := by
      have e := ShadowBarrier.smallOrbit (x:=orbit z f) (by omega) (12-f)
      rw [← orbit_add,Nat.add_sub_of_le early] at e
      exact e
    exact Nat.le_trans h (show 2^1≤2^(k-12) from Nat.pow_le_pow_right (by decide) (by omega))
  · have h := ShadowBarrier.halves (orbit z 12) (f-12)
    rw [← orbit_add,Nat.add_sub_of_le (by omega),hit,Nat.mul_one] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

def reject (w H k : Nat) : Bool :=
  if 9*2^k > norm w H-1 then true
  else if anchor w H k > (2^k+2)/3 then true
  else decide (orbit (3*anchor w H k-2) 12 > 2^(k-12))

theorem necessary {w H B r k t l f : Nat} {ps : List Seed}
    (c : Cert r l f k ps) (ht : 0<t) (d : Data w H B r k t) :
    reject w H k=false := by
  obtain ⟨_,_,cap,ha,_,⟨j,hj,hit⟩⟩ := decode c ht d
  obtain ⟨_,_,hk,sz⟩ := limits c
  have h := after12 hit hj hk
  unfold reject
  rw [if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]

def test (w : Nat) : Bool :=
  decide ((m w-1)%4096 ≠ 0) &&
  (List.range 6).all (fun H => if (m w-1)%4^H=0 then
    (List.range 54).all (fun j => reject w H (36+j)) else true)

theorem sample : (List.range 128).all test=true := by decide +kernel

theorem excluded {w : Nat} (hw : w<128) : ¬Guard w := by
  rintro ⟨r,l,f,k,ps,H,B,t,c,ht,d⟩
  have ok := List.all_eq_true.mp sample w (List.mem_range.mpr hw)
  unfold test at ok
  obtain ⟨h0,hh⟩ := Bool.and_eq_true_iff.mp ok
  have hmod := of_decide_eq_true h0
  obtain ⟨div,hn,cap,_⟩ := decode c ht d
  have hH : H<6 := by
    apply Nat.lt_of_not_ge
    intro high
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le high
    apply hmod
    apply Nat.mod_eq_zero_of_dvd
    apply Nat.dvd_trans _ div
    rw [hu,Nat.pow_add]
    exact ⟨4^u,rfl⟩
  have bound : norm w H ≤ m w := by
    have le := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (show 3≤4 by decide) H)
    rw [hn,d.1];omega
  have hK : k<90 := by
    apply Nat.lt_of_not_ge
    intro high
    have le : 2^90 ≤ 2^k := Nat.pow_le_pow_right (by decide) high
    unfold m at bound
    omega
  have row := List.all_eq_true.mp hh H (List.mem_range.mpr hH)
  have low := (limits c).2.2.1
  rw [if_pos (Nat.mod_eq_zero_of_dvd div)] at row
  have bad := List.all_eq_true.mp row (k-36) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le low,necessary c ht d] at bad
  contradiction

theorem liveBlock (w : Nat) (hw : w<128) : LiveNow (a+ad*w) ∧
    ¬K17FirstTwo.Candidate (a+ad*w) ∧ ¬Guard w :=
  ⟨(Rest28Mixed.fresh w).1,(Rest28Mixed.fresh w).2,excluded hw⟩
end AnchorDecode
