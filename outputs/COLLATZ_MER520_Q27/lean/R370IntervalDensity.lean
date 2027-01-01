import R370GeneralFrame

namespace R370IntervalDensity
open R370Multi R370GeneralFrame
def seg (g : Nat → ℚ) (a m : Nat) := ((List.range m).map fun i => g (a+i)).sum

theorem seg_add (g : Nat → ℚ) (a m k : Nat) :
    seg g a (m+k)=seg g a m+seg g (a+m) k := by
  unfold seg
  rw [List.range_add,List.map_append,List.sum_append,List.map_map]
  simp [Function.comp_def,Nat.add_assoc]

theorem seg_le (g h : Nat → ℚ) (a m : Nat) (hle : ∀ i, g i≤h i) : seg g a m≤seg h a m := by
  induction m with
  | zero => simp [seg]
  | succ m ih =>
      rw [seg_add,seg_add]
      simpa [seg] using add_le_add ih (hle (a+m))

theorem seg_constant (c : ℚ) (a m : Nat) :
    seg (fun _=>c) a m = (m:ℚ)*c := by
  induction m with
  | zero => simp [seg]
  | succ m ih =>
      rw [seg_add,ih]
      simp [seg,Nat.cast_add]
      ring

theorem block_repeat (g : Nat → ℚ) (q : Nat) (e : ℚ)
    (h : ∀ v,seg g (q*v) q≤e*q) (v k : Nat) :
    seg g (q*v) (q*k)≤e*(q*k) := by
  induction k with
  | zero => simp [seg]
  | succ k ih =>
      rw [Nat.mul_add,Nat.mul_one,seg_add,←Nat.mul_add]
      push_cast
      nlinarith [h (v+k)]

theorem prefix_bound (g : Nat → ℚ) (q : Nat) (hq : 0<q) (e : ℚ) (he : 0≤e)
    (h : ∀ v,seg g (q*v) q≤e*q) (hu : ∀ i,g i≤1) (m : Nat) :
    seg g 0 m≤e*m+q := by
  have ha : q*(m/q)+m%q=m := Nat.div_add_mod _ _
  have hb : m%q<q := Nat.mod_lt _ hq
  have hc := block_repeat g q e h 0 (m/q)
  simp only [Nat.mul_zero] at hc
  have hd := seg_le g (fun _=>1) (q*(m/q)) (m%q) hu
  rw [seg_constant] at hd
  conv_lhs => rw [←ha,seg_add,Nat.zero_add]
  push_cast at *
  have hhc : (q:ℚ)*(m/q:Nat)≤m := by exact_mod_cast (show q*(m/q)≤m by omega)
  have hec := mul_le_mul_of_nonneg_left hhc he
  have hbc : (m%q:Nat) < (q:ℚ) := by exact_mod_cast hb
  linarith

def defect (F : Frame) (n i : Nat) : ℚ :=
  if iter (F.lower i) n=iter (F.upper i) n then 0 else 1

theorem defect_block (F : Frame) (n v : Nat) :
    seg (defect F n) (2^n*v) (2^n)=((List.range (2^n)).map (frameFail F n v)).sum := by
  unfold seg defect frameFail
  simp only [Nat.add_comm (2^n*v)]

theorem fixed_horizon_prefix (F : Frame) (ok : F.valid) (e : ℚ) (he : 0<e) :
    ∃ n : Nat, ∀ m : Nat,seg (defect F n) 0 m≤e*m+(2:ℚ)^n := by
  obtain ⟨n,hn⟩ := eventual_frame_defect F ok e he
  refine ⟨n,?_⟩
  intro m
  have hb : ∀ v,seg (defect F n) (2^n*v) (2^n)≤e*(2^n:Nat) := by
    intro v
    rw [defect_block]
    push_cast
    exact (hn n le_rfl v).le
  have h := prefix_bound (defect F n) (2^n) (by positivity) e he.le hb
    (by intro i; unfold defect; split <;> norm_num) m
  exact_mod_cast h

end R370IntervalDensity
