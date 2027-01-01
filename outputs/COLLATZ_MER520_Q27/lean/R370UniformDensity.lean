import R370IntervalDensity

namespace R370UniformDensity
open R370Multi R370GeneralFrame R370IntervalDensity

theorem seg_nonneg (g : Nat → ℚ) (a m : Nat) (hg : ∀ i, 0≤g i) : 0≤seg g a m := by
  have h := seg_le (fun _=>0) g a m hg
  rw [seg_constant] at h
  simpa using h

-- Discard the left fragment of the enclosing aligned interval, keeping its mass.
theorem arbitrary_interval_bound (g : Nat → ℚ) (q : Nat) (hq : 0<q) (e : ℚ) (he : 0≤e)
    (h : ∀ v,seg g (q*v) q≤e*q) (hl : ∀ i,0≤g i) (hu : ∀ i,g i≤1) (a m : Nat) :
    seg g a m≤e*m+(e+1)*q := by
  let v := a/q
  let r := a%q
  have eq : q*v+r=a := Nat.div_add_mod _ _
  have hr : r<q := Nat.mod_lt _ hq
  let g' := fun i=>g (q*v+i)
  have gs (j k : Nat) : seg g' j k=seg g (q*v+j) k := by
    unfold seg g'
    simp [Nat.add_assoc]
  have hb : ∀ w,seg g' (q*w) q≤e*q := by
    intro w
    rw [gs,←Nat.mul_add]
    exact h (v+w)
  have hp := prefix_bound g' q hq e he hb (fun i=>hu (q*v+i)) (r+m)
  rw [gs,Nat.add_zero,seg_add,eq] at hp
  have ha := seg_nonneg g (q*v) r hl
  have hrq : (r:ℚ)≤q := by exact_mod_cast hr.le
  push_cast at hp
  have er := mul_le_mul_of_nonneg_left hrq he
  nlinarith

theorem fixed_horizon_uniform (F : Frame) (ok : F.valid) (e : ℚ) (he : 0<e) :
    ∃ n : Nat, ∀ a m : Nat, seg (defect F n) a m≤e*m+(e+1)*(2:ℚ)^n := by
  obtain ⟨n,hn⟩ := eventual_frame_defect F ok e he
  refine ⟨n,?_⟩
  intro a m
  have hb : ∀ v,seg (defect F n) (2^n*v) (2^n)≤e*(2^n:Nat) := by
    intro v
    rw [defect_block]
    push_cast
    exact (hn n le_rfl v).le
  have h := arbitrary_interval_bound (defect F n) (2^n) (by positivity) e he.le hb
    (by intro i; unfold defect; split <;> norm_num)
    (by intro i; unfold defect; split <;> norm_num) a m
  exact_mod_cast h

-- An arbitrary orbit-invariant predicate can disagree only on failures.
noncomputable def mismatch (P : Nat → Prop) (F : Frame) (i : Nat) : ℚ := by
  classical
  exact if (P (F.lower i) ↔ P (F.upper i)) then 0 else 1

theorem mismatch_le (P : Nat → Prop) (inv : ∀ x n, P (iter x n) ↔ P x)
    (F : Frame) (n i : Nat) : mismatch P F i ≤ defect F n i := by
  classical
  unfold mismatch defect
  by_cases hm : iter (F.lower i) n=iter (F.upper i) n
  · have h := inv (F.upper i) n
    rw [←hm] at h
    have eq : P (F.lower i) ↔ P (F.upper i) := (inv (F.lower i) n).symm.trans h
    simp [hm,eq]
  · simp [hm]; split <;> norm_num

theorem invariant_uniform (P : Nat → Prop) (inv : ∀ x n, P (iter x n) ↔ P x)
    (F : Frame) (ok : F.valid) (e : ℚ) (he : 0<e) :
    ∃ n : Nat, ∀ a m : Nat,seg (mismatch P F) a m≤e*m+(e+1)*(2:ℚ)^n := by
  obtain ⟨n,hn⟩ := fixed_horizon_uniform F ok e he
  exact ⟨n,fun a m => (seg_le _ _ a m (mismatch_le P inv F n)).trans (hn a m)⟩

def shiftFrame (h : Nat) : Frame := ⟨0,h,1,1,⟨0,h⟩⟩
theorem shift_valid (h : Nat) : (shiftFrame h).valid := by
  unfold Frame.valid
  simp [shiftFrame,Rel,p,Canon]

theorem invariant_shift_uniform (P : Nat → Prop) (inv : ∀ x n, P (iter x n) ↔ P x)
    (h : Nat) (e : ℚ) (he : 0<e) :
    ∃ n : Nat, ∀ a m : Nat,seg (mismatch P (shiftFrame h)) a m≤e*m+(e+1)*(2:ℚ)^n :=
  invariant_uniform P inv _ (shift_valid h) e he

noncomputable def bad (P : Nat → Prop) (i : Nat) : ℚ := by
  classical
  exact if P i then 0 else 1

theorem mismatch_shift (P : Nat → Prop) (h i : Nat) :
    mismatch P (shiftFrame h) i = (@ite ℚ (P i ↔ P (i+h)) (Classical.propDecidable _) 0 1) := by
  classical
  unfold mismatch
  simp [shiftFrame,Frame.lower,Frame.upper,Nat.add_comm]

theorem seg_add_fun (g h : Nat → ℚ) (a m : Nat) :
    seg (fun i => g i+h i) a m=seg g a m+seg h a m := by
  unfold seg
  exact List.sum_map_add

theorem finite_shift_sum (P : Nat → Prop) (inv : ∀ x n, P (iter x n) ↔ P x)
    (e : ℚ) (he : 0<e) (L : Nat) :
    ∃ C : ℚ, ∀ a m : Nat,
      seg (fun i => ((List.range L).map (fun h=>mismatch P (shiftFrame h) i)).sum) a m
        ≤ (L:ℚ)*e*m+C := by
  induction L with
  | zero =>
      refine ⟨0,?_⟩
      intro a m
      simp only [List.range_zero,List.map_nil,List.sum_nil,Nat.cast_zero,zero_mul,zero_add]
      exact (seg_constant 0 a m).le.trans (by simp)
  | succ L ih =>
      obtain ⟨C,hC⟩ := ih
      obtain ⟨n,hn⟩ := invariant_shift_uniform P inv L e he
      refine ⟨C+(e+1)*(2:ℚ)^n,?_⟩
      intro a m
      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
      rw [seg_add_fun]
      push_cast
      nlinarith [hC a m,hn a m]

theorem shift_sum_ge (P : Nat → Prop) (L i : Nat)
    (cover : ∃ h<L,P (i+h)) :
    bad P i≤((List.range L).map (fun h=>mismatch P (shiftFrame h) i)).sum := by
  classical
  have hn : ∀ h, 0≤mismatch P (shiftFrame h) i := by
    intro h; rw [mismatch_shift]; split <;> norm_num
  by_cases hp : P i
  · simp [bad,hp]
    exact R370PrefixMass.sum_nonneg _ (by
      intro x hx
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp hx
      exact hn h)
  · obtain ⟨h,hh,hy⟩ := cover
    have hu : mismatch P (shiftFrame h) i=1 := by rw [mismatch_shift]; simp [hp,hy]
    have hm : (1:ℚ)∈((List.range L).map (fun h=>mismatch P (shiftFrame h) i)) := by
      exact List.mem_map.mpr ⟨h,List.mem_range.mpr hh,hu⟩
    simp [bad,hp]
    exact R370PrefixMass.sum_ge_member _ _ hm (by
      intro x hx
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
      exact hn k)

-- This is a sufficient condition, not a proof of bounded gaps.
theorem syndetic_uniform (P : Nat → Prop) (inv : ∀ x n, P (iter x n) ↔ P x)
    (A L : Nat) (hL : 0<L) (cover : ∀ i≥A,∃ h<L,P (i+h))
    (e : ℚ) (he : 0<e) :
    ∃ C : ℚ, ∀ a m : Nat, A≤a → seg (bad P) a m≤e*m+C := by
  have hLq : (0:ℚ)<L := by exact_mod_cast hL
  obtain ⟨C,hC⟩ := finite_shift_sum P inv (e/L) (div_pos he hLq) L
  refine ⟨C,?_⟩
  intro a m ha
  have h : seg (bad P) a m≤seg (fun i => ((List.range L).map (fun h=>mismatch P (shiftFrame h) i)).sum) a m := by
    unfold seg
    apply List.sum_le_sum
    intro i hi
    exact shift_sum_ge P L (a+i) (cover _ (by omega))
  have hc := hC a m
  have eq : (L:ℚ)*(e/L)=e := by field_simp
  rw [eq] at hc
  exact h.trans hc

end R370UniformDensity
