import P5J67Schedule
import TerrasUniform91

namespace P5J67Terras91

open P5J67Crossing TerrasClock

/-- Consume the physical J67 connector, with the original seed and exact
book. The 89/90 branch uses the existing 90-run extension. At 91 runs the
separate exact-91 consumer dispenses with the Weaver86 term. -/
theorem consume {N m r a : Nat} (base : Terras90SourceBridge.Inputs)
    (delay : m=77 → Terras91Delay.OrdinaryDelay2480)
    (weaver86 : m≤76 → TerrasUniformFirstDescent.Weaver86) (seed : 2≤N)
    (sizes : m=75 ∨ m=76 ∨ m=77)
    (word : P5J67Schedule.PhysicalWord N m r a)
    (gate : 3^P5J67Schedule.totalOdds m r<2^P5J67Schedule.totalTime m r a) :
    ∃ t, P5J67Schedule.exitTime m r+1<t ∧ t≤P5J67Schedule.totalTime m r a ∧
      FirstContraction N t ∧ oddRuns N t=m+14 ∧
      (∀ j<t, N≤orbit N j) ∧ orbit N t<N ∧ orbit N (P5J67Schedule.totalTime m r a)<N ∧
      2^t*orbit N t=2^P5J67Schedule.totalTime m r a*orbit N (P5J67Schedule.totalTime m r a) ∧
      2^t*orbit N t=3^P5J67Schedule.totalOdds m r*N+additive N (P5J67Schedule.totalTime m r a) := by
  obtain ⟨t,after,before,first,runs,count,book,factor⟩ :=
    P5J67Schedule.firstCrossing sizes word gate
  have payment : orbit N t<N := by
    by_cases small : m≤76
    · exact (TerrasUniformFirstDescent.firstDescentAtMost90FromWeaver
        base (weaver86 small) seed first (by omega)).1
    · have input : TerrasUniform91.Inputs := ⟨base,delay (by omega)⟩
      exact (TerrasUniform91.firstDescentAtExactly91 input seed first (by omega)).1
  let S := P5J67Schedule.totalTime m r a
  have terminal : orbit N S≤orbit N t := by
    rw [factor]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have power : 2^S=2^t*2^(S-t) := by rw [←Nat.pow_add,Nat.add_sub_of_le before]
  have sameScale : 2^t*orbit N t=2^S*orbit N S := by rw [factor,power,Nat.mul_assoc]
  refine ⟨t,after,before,first,runs,fun _ earlier => prior_no_descent first earlier,
    payment,Nat.lt_of_le_of_lt terminal payment,sameScale,?_⟩
  simpa only [count,book] using exact_book N t

theorem consume89 (base : Terras90SourceBridge.Inputs)
    (weaver86 : TerrasUniformFirstDescent.Weaver86) (h : Nat) :
    orbit (seed89 h) 287<seed89 h ∧ (∀ t<287, seed89 h≤orbit (seed89 h) t) ∧
      2^287*orbit (seed89 h) 287=3^181*seed89 h+
        1521000725663032325541066887695858809196510297284462709827720706570042805077952857216691 := by
  obtain ⟨first,count,runs,book,_⟩ := crossing89 h
  have size : 2≤seed89 h := by unfold seed89; omega
  have result := TerrasUniformFirstDescent.firstDescentAtMost90FromWeaver base weaver86 size first
    (show oddRuns (seed89 h) 287≤90 by omega)
  simpa only [count,book] using result

theorem consume90 (base : Terras90SourceBridge.Inputs)
    (weaver86 : TerrasUniformFirstDescent.Weaver86) (h : Nat) :
    orbit (seed90 h) 291<seed90 h ∧ (∀ t<291, seed90 h≤orbit (seed90 h) t) ∧
      2^291*orbit (seed90 h) 291=3^183*seed90 h+
        13689099490709204075108347158826630017560023806356173719344546260310148142488660729809995 := by
  obtain ⟨first,count,runs,book,_⟩ := crossing90 h
  have size : 2≤seed90 h := by unfold seed90; omega
  have result := TerrasUniformFirstDescent.firstDescentAtMost90FromWeaver base weaver86 size first
    (show oddRuns (seed90 h) 291≤90 by omega)
  simpa only [count,book] using result

theorem consume91 (input : TerrasUniform91.Inputs) (h : Nat) :
    orbit (seed91 h) 294<seed91 h ∧ (∀ t<294, seed91 h≤orbit (seed91 h) t) ∧
      2^294*orbit (seed91 h) 294=3^185*seed91 h+
        123202639094318141837885085785950876036371663303573638121261395552229436456694626687168163 := by
  obtain ⟨first,count,runs,book,_⟩ := crossing91 h
  have size : 2≤seed91 h := by unfold seed91; omega
  have result := TerrasUniform91.firstDescentAtExactly91 input size first runs
  simpa only [count,book] using result

end P5J67Terras91
