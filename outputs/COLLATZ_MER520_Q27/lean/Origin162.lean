import Origin1030
namespace Incoming
open TerrasClock (orbit oddCount shortcut)
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 16384

theorem shiftLift {z l d j : Nat} (win : Win z j l d) (lt : l<d) (range : l<28)
    (n e u : Nat) (long : 28≤e) (short : e<2*3^n)
    (form : orbit z j=orbit 27 j+3^(n+1)*u) (price : oddCount z j=oddCount 27 j)
    (test : smallCheck 27 j n=true)
    (hit : 3^(n+1) ∣ 2^e*orbit 27 j+1) : False := by
  obtain ⟨_,dvd,cost⟩ := win
  rw [price] at cost
  rw [form,Nat.mul_add,Nat.add_right_comm] at dvd
  have move (t : Nat) (low : t≤d) (cap : t≤n+1) : 3^t ∣ 2^l*orbit 27 j+1 := by
    have mul := Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 cap) u) (2^l)
    exact (Nat.dvd_add_iff_left mul).mpr (Nat.dvd_trans (Nat.pow_dvd_pow _ low) dvd)
  by_cases high : n<d
  · exact singleShift (by omega : l<e) short hit (move (n+1) high (Nat.le_refl _))
  have small := List.all_eq_true.mp test d (List.mem_range.mpr (by omega))
  have good := of_decide_eq_true (List.all_eq_true.mp small l (List.mem_range.mpr lt))
  exact (good.resolve_left (Nat.not_le_of_lt cost))
    (Nat.mod_eq_zero_of_dvd (move d (Nat.le_refl _) (by omega)))

theorem shifted {i t : Nat} (h : 9*i+7=2^(4+162*t)) : ∃ u, 16*i+11=27+6912*u := by
  have m : (2^(162*t))%243=1 := by
    rw [Nat.pow_mul,Nat.pow_mod,show 2^162%243=1 by decide,Nat.one_pow]
  rw [Nat.pow_add] at h
  exact ⟨(2^(162*t))/243,by omega⟩

/-- Uniform in t, all d. It applies to the actual starting branch for
    m=4+162t. A later cut or a larger shift is not excluded. -/
theorem clear27 {i t j l d : Nat} (h : 9*i+7=2^(4+162*t)) (le : j≤4+162*t+4)
    (small : l≤27) : ¬Win (16*i+11) j l d := by
  intro win
  let z := 16*i+11
  obtain ⟨eq,p⟩ := nexoEq z j
  have dvd := win.2.1
  have cost := win.2.2
  rw [←eq] at dvd
  rw [←p] at cost
  have lt := (Min223.bound _ _ _ _ _ h le dvd cost).1
  have slim : j≤6 := by
    by_cases deep : 7≤j
    · have a : Win (16*i+11) (j-4+1+3) l d := by rw [show j-4+1+3=j by omega];exact win
      obtain ⟨pos,div,_⟩ := logarithmic h (show j-4≤4+162*t by omega) a
      have := Nat.le_of_dvd pos div
      have cap := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤j-4)
      omega
    omega
  obtain ⟨u,eu⟩ := shifted h
  have x0 : orbit (16*i+11) 0=27+6912*u := eu
  have x1 : orbit (16*i+11) 1=41+10368*u := by rw [orbit,x0];unfold shortcut;split <;> omega
  have x2 : orbit (16*i+11) 2=62+15552*u := by rw [orbit,x1];unfold shortcut;split <;> omega
  have x3 : orbit (16*i+11) 3=31+7776*u := by rw [orbit,x2];unfold shortcut;split <;> omega
  have x4 : orbit (16*i+11) 4=47+11664*u := by rw [orbit,x3];unfold shortcut;split <;> omega
  have x5 : orbit (16*i+11) 5=71+17496*u := by rw [orbit,x4];unfold shortcut;split <;> omega
  have x6 : orbit (16*i+11) 6=107+26244*u := by rw [orbit,x5];unfold shortcut;split <;> omega
  have same : oddCount (16*i+11) j=oddCount 27 j := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [oddCount,x0,x1,x2,x3,x4,x5,
        show orbit 27 0=27 by decide,show orbit 27 1=41 by decide,show orbit 27 2=62 by decide,
        show orbit 27 3=31 by decide,show orbit 27 4=47 by decide,show orbit 27 5=71 by decide,
        show (27+6912*u)%2=1 by omega,
        show (41+10368*u)%2=1 by omega,
        show (62+15552*u)%2=0 by omega,
        show (31+7776*u)%2=1 by omega,
        show (47+11664*u)%2=1 by omega,
        show (71+17496*u)%2=1 by omega,
        Nat.add_zero] <;> decide
  have useShift := shiftLift win lt (by omega)
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have m := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 win.1) win.2.1)
    change (2^l*orbit (16*i+11) 0+1)%3=0 at m
    rw [Nat.add_mod,Nat.mul_mod,x0,show (27+6912*u)%3=0 by omega,Nat.mul_zero] at m
    revert m;decide
  · exact useShift 3 28 (128*u) (by decide) (by decide)
      (by rw [x1, show orbit 27 1=41 by decide];omega) same (by decide +kernel) (by decide +kernel)
  · exact useShift 4 60 (64*u) (by decide) (by decide)
      (by rw [x2, show orbit 27 2=62 by decide];omega) same (by decide +kernel) (by decide +kernel)
  · exact useShift 4 61 (32*u) (by decide) (by decide)
      (by rw [x3, show orbit 27 3=31 by decide];omega) same (by decide +kernel) (by decide +kernel)
  · exact useShift 5 344 (16*u) (by decide) (by decide)
      (by rw [x4, show orbit 27 4=47 by decide];omega) same (by decide +kernel) (by decide +kernel)
  · exact useShift 6 1164 (8*u) (by decide) (by decide)
      (by rw [x5, show orbit 27 5=71 by decide];omega) same (by decide +kernel) (by decide +kernel)
  · exact useShift 7 612 (4*u) (by decide) (by decide)
      (by rw [x6, show orbit 27 6=107 by decide];omega) same (by decide +kernel) (by decide +kernel)
end Incoming
