import LastSplice

namespace P53Local345
open TerrasClock
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

/-- t is the original positive parameter minus one. All calculations
    take place over natural numbers, even at the first parameter. -/
def D : Nat := 2^92 * 3^35
def base : Nat := D-6107
def seed (t : Nat) : Nat := base+D*t
def xa : Nat := 3*base+2
def xb : Nat := 3*D
def ya : Nat := 27*base+20
def yb : Nat := 27*D

def rootTest (n : Nat) : Bool :=
  screen ya yb 32 (orbit ya n) (slope ya yb n)

def apart (p q : Nat) : Bool :=
  (decide (orbit xa p < orbit ya q) && decide (slope xa xb p ≤ slope ya yb q)) ||
  (decide (orbit ya q < orbit xa p) && decide (slope ya yb q ≤ slope xa xb p))

theorem prefixChecked :
    (List.range 33).all (fun n => legal xa xb n && legal ya yb n) = true := by
  decide +kernel

theorem separateChecked :
    (List.range 33).all (fun p => (List.range 33).all (apart p)) = true := by
  decide +kernel

private theorem root0 : rootTest 0 = true := by decide +kernel
private theorem root1 : rootTest 1 = true := by decide +kernel
private theorem root2 : rootTest 2 = true := by decide +kernel
private theorem root3 : rootTest 3 = true := by decide +kernel
private theorem root4 : rootTest 4 = true := by decide +kernel
private theorem root5 : rootTest 5 = true := by decide +kernel
private theorem root6 : rootTest 6 = true := by decide +kernel
private theorem root7 : rootTest 7 = true := by decide +kernel
private theorem root8 : rootTest 8 = true := by decide +kernel
private theorem root9 : rootTest 9 = true := by decide +kernel
private theorem root10 : rootTest 10 = true := by decide +kernel
private theorem root11 : rootTest 11 = true := by decide +kernel
private theorem root12 : rootTest 12 = true := by decide +kernel
private theorem root13 : rootTest 13 = true := by decide +kernel
private theorem root14 : rootTest 14 = true := by decide +kernel
private theorem root15 : rootTest 15 = true := by decide +kernel
private theorem root16 : rootTest 16 = true := by decide +kernel
private theorem root17 : rootTest 17 = true := by decide +kernel
private theorem root18 : rootTest 18 = true := by decide +kernel
private theorem root19 : rootTest 19 = true := by decide +kernel
private theorem root20 : rootTest 20 = true := by decide +kernel
private theorem root21 : rootTest 21 = true := by decide +kernel
private theorem root22 : rootTest 22 = true := by decide +kernel
private theorem root23 : rootTest 23 = true := by decide +kernel
private theorem root24 : rootTest 24 = true := by decide +kernel
private theorem root25 : rootTest 25 = true := by decide +kernel
private theorem root26 : rootTest 26 = true := by decide +kernel
private theorem root27 : rootTest 27 = true := by decide +kernel
private theorem root28 : rootTest 28 = true := by decide +kernel
private theorem root29 : rootTest 29 = true := by decide +kernel
private theorem root30 : rootTest 30 = true := by decide +kernel
private theorem root31 : rootTest 31 = true := by decide +kernel
private theorem root32 : rootTest 32 = true := by decide +kernel

theorem rootsChecked : (List.range 33).all rootTest = true := by
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32] : List Nat).all rootTest = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    root0, root1, root2, root3, root4, root5, root6, root7, root8, root9, root10, root11, root12, root13, root14, root15, root16, root17, root18, root19, root20, root21, root22, root23, root24, root25, root26, root27, root28, root29, root30, root31, root32]

theorem prefixOK {n : Nat} (h : n≤32) :
    legal xa xb n = true ∧ legal ya yb n = true :=
  by
    have hh := List.all_eq_true.mp prefixChecked n (List.mem_range.mpr (by omega))
    simpa only [Bool.and_eq_true] using hh

/-- The clocks p,q are independent, and t is unrestricted. -/
theorem apartXY (t p q : Nat) (hp : p≤32) (hq : q≤32) :
    orbit (xa+xb*t) p ≠ orbit (ya+yb*t) q := by
  have row := List.all_eq_true.mp separateChecked p (List.mem_range.mpr (by omega))
  have ok := List.all_eq_true.mp row q (List.mem_range.mpr (by omega))
  simp only [apart,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [forward (prefixOK hp).1,forward (prefixOK hq).2]
  rcases ok with h | h
  · exact Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2))
  · exact Ne.symm (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2)))

/-- The earlier part of any proposed chain has disappeared from the hypotheses.
    Even an ineligible smaller source cannot be its final source at this budget. -/
theorem apartYY (t j p q : Nat) (small : j < seed t) (hp : p≤32) (hq : q≤32) :
    orbit (27*j+20) p ≠ orbit (ya+yb*t) q := by
  have lt : 27*j+20 < ya+yb*t := by
    unfold seed at small
    unfold ya yb
    rw [Nat.mul_assoc]
    omega
  have root := List.all_eq_true.mp rootsChecked q (List.mem_range.mpr (by omega))
  rw [forward (prefixOK hq).2]
  exact screenSound (by omega) lt root p hp

end P53Local345
