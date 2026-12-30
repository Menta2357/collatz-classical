import Composition
import SeedBlock

namespace K2Reserve
open K2LocalHistory R370ReserveXVeto62 Pruned370 SeedBlock
open scoped Classical
set_option maxHeartbeats 1500000

theorem scaled (v t s o : ℕ) (ht : t≤133) :
    orbit (3*J (2^94*v)+2) t * 2^s ≡ orbit baseX t * 2^s [MOD q t s o] := by
  let d := 2^(133-t)*3^14
  have E : 3*J (2^94*v)+2 = baseX + 2^t*d*v := by
    have e : 2^t*d = (2:ℕ)^133*3^14 := by
      unfold d
      rw [←mul_assoc, ←pow_add,Nat.add_sub_of_le ht]
    rw [e]
    unfold baseX J
    ring
  have m : orbit (3*J (2^94*v)+2) t ≡ orbit baseX t [MOD d] :=
    R370ReserveXVetoAP62.orbitMod t _ _ _ (by rw [E,Nat.add_mul_mod_self_left])
  apply Nat.ModEq.of_dvd _ (m.mul_right' (2^s))
  unfold q d
  rw [mul_right_comm (2^(133-t)),←pow_add]
  exact Nat.mul_dvd_mul (pow_dvd_pow _ (min_le_right _ _)) (pow_dvd_pow _ (min_le_left _ _))

theorem safe (v : ℕ) : ¬R370ReserveShiftedSeedActive.Cut (J (2^94*v)) := by
  rintro ⟨p,h,b,E⟩
  have need := necessary _ p b E h.2.2.2.2.2.2.2.1
  let B := 3*seed p.u+2
  let D := 3^(oddCount B p.sx+1)*2^22
  let x := orbit (3*J (2^94*v)+2) p.tx
  let y := orbit B p.sx
  change y≤x ∧ (x-y)*2^p.sx%D=0 at need
  have ht := h.2.2.2.1
  have hs := h.2.2.2.2.1
  have same : x*2^p.sx ≡ y*2^p.sx [MOD D] := by
    unfold Nat.ModEq
    conv => lhs; lhs; lhs; rw [show x=(x-y)+y by omega]
    rw [Nat.add_mul,Nat.add_mod,need.2,Nat.zero_add,Nat.mod_mod]
  have dvd : q p.tx p.sx (oddCount B p.sx) ∣ D := by
    unfold D q
    rw [mul_comm (3^_)]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (min_le_left _ _)) (pow_dvd_pow _ (min_le_right _ _))
  have a := List.all_eq_true.mp (valid p.u h.1) p.tx (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp a p.sx (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true z) ((scaled v p.tx p.sx _ ht).symm.trans (same.of_dvd dvd))

def excluded (w : ℕ) := w%256=32 ∨ w%256=57 ∨ veto (J w)
theorem free (v : ℕ) : ¬excluded (2^94*v) := by
  have a : (2^94*v)%256=0 := by omega
  have b : J (2^94*v)%2^64=J 0%2^64 := by unfold J; omega
  have c : J (2^94*v)%2^50=J 0%2^50 := by unfold J; omega
  rintro (e|e|r|d|⟨k,hk,h⟩|⟨arm,k,h⟩)
  · omega
  · omega
  · exact safe v r
  · unfold R370ApJDirect64Cylinder.Cut at d
    rw [b] at d
    exact absurd d (by decide)
  · have eq := R370Direct64Tower.onSwap hk h
    rw [b] at eq
    exact absurd eq (by decide)
  · have eq := R370ShortDelta.entry50 _ h
    rw [c] at eq
    exact absurd eq (by cases arm <;> decide)

open Debit
theorem saved (n v : ℕ) (hn : 94≤n) :
    C n v excluded ≤ (2:ℚ)^n * (1-1/2^94) := by
  induction n, hn using Nat.le_induction generalizing v with
  | base =>
    have sub : ((Finset.range (2^94)).filter fun u => excluded (u+2^94*v)) ⊂
        Finset.range (2^94) := by
      refine ⟨Finset.filter_subset _ _,fun h=>?_⟩
      have z := Finset.mem_filter.mp (h (Finset.mem_range.mpr (by decide : 0<2^94)))
      exact free v (by simpa only [zero_add] using z.2)
    have h := Finset.card_lt_card sub
    rw [Finset.card_range] at h
    have r : ((Finset.range (2^94)).filter fun u => excluded (u+2^94*v)).card ≤ 19807040628566084398385987583 := by omega
    unfold C
    norm_num
    exact_mod_cast r
  | succ n _ ih =>
    rw [splitBlock,pow_succ]
    linarith only [ih (2*v),ih (2*v+1)]

theorem positive (ε : ℚ) (he : 0<ε) :
    ∃ N : ℕ, ∀ n, N≤n → ∀ v, (1/(2:ℚ)^94-ε)*2^n < C n v (hit n) := by
  obtain ⟨N,h⟩ := R370LocalDensity.eventual_block_defect ε he
  refine ⟨max N 94,fun n hn v=>?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp hn
  have hh : C n v (fun w=>veto (J w)) ≤ C n v excluded := by
    unfold C
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,f⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨i,.inr (.inr f)⟩
  linarith only [finite n v,hh,saved n v b,h n a v]
end K2Reserve
