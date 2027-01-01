import CollatzResidualBase0Rank0P53Phase55_57_69

namespace P53Balance
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- The extra 1,2 round trips have zero score. A score only exists with
    a physical witness, never assumed for untested inputs. -/
def score (x n : Nat) : Int := (n : Int) - 2 * (oddCount x n : Int)
def Has (x : Nat) (s : Int) : Prop := ∃ k, orbit x k = 1 ∧ score x k = s

theorem plus (x m n : Nat) :
    score x (m+n) = score x m + score (orbit x m) n := by
  unfold score
  rw [oddCount_add]
  omega

theorem loop (k : Nat) (h : orbit 1 k = 1) : score 1 k = 0 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => exact False.elim ((by decide : orbit 1 1 ≠ 1) h)
    | n+2 =>
      rw [Nat.add_comm n 2,orbit_add] at h
      rw [Nat.add_comm n 2,plus]
      have a : orbit 1 2 = 1 := by decide
      have b : score 1 2 = 0 := by decide
      rw [a] at h
      rw [a,b,ih n (by omega) h,Int.zero_add]

theorem same {x p q : Nat} (hp : orbit x p = 1) (hq : orbit x q = 1) (le : p ≤ q) :
    score x p = score x q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [orbit_add,hp] at hq
  rw [plus,hp,loop k hq,Int.add_zero]

theorem unique {x : Nat} {s t : Int} (a : Has x s) (b : Has x t) : s=t := by
  obtain ⟨p,hp,rfl⟩ := a
  obtain ⟨q,hq,rfl⟩ := b
  rcases Nat.le_total p q with l|l
  · exact same hp hq l
  · exact (same hq hp l).symm

theorem backward {x k : Nat} {t : Int} (h : Has (orbit x k) t) :
    Has x (score x k+t) := by
  obtain ⟨n,ho,rfl⟩ := h
  exact ⟨k+n,by rwa [orbit_add],plus x k n⟩

theorem forward {x : Nat} (k : Nat) {s : Int} (h : Has x s) :
    Has (orbit x k) (s-score x k) := by
  have hc : Converges x := by obtain ⟨n,hn,_⟩ := h; exact ⟨n,hn⟩
  obtain ⟨m,hm⟩ := (converges_shift x k).mpr hc
  have hy : Has (orbit x k) (score (orbit x k) m) := ⟨m,hm,rfl⟩
  have eq := unique h (backward hy)
  exact ⟨m,hm,by omega⟩

/-- On positive slopes this is v₂ + 2 v₃. -/
def val (n : Nat) : Nat :=
  if n=0 then 0 else
  if n%2=0 then val (n/2)+1 else
  if n%3=0 then val (n/3)+2 else 0
termination_by n
decreasing_by all_goals omega

theorem v2 (n : Nat) (h : 0<n) : val (2*n) = val n + 1 := by
  rw [val,if_neg (by omega),if_pos (by omega),show 2*n/2=n by omega]

theorem v3 (n : Nat) (h : 0<n) : val (3*n) = val n + 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n%2=0
    · have eq : n=2*(n/2) := by omega
      have w := ih (n/2) (by omega) (by omega)
      have a := v2 (n/2) (by omega)
      rw [← eq] at a
      rw [show 3*n=2*(3*(n/2)) by omega,v2 _ (by omega),w,a]
    · rw [val,if_neg (by omega),if_neg (by omega),if_pos (by omega),
          show 3*n/3=n by omega]

theorem vp2 (k n : Nat) (h : 0<n) : val (2^k*n)=val n+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,v2 _ (Nat.mul_pos (Nat.pow_pos (by decide)) h),ih]
    omega

theorem vp3 (k n : Nat) (h : 0<n) : val (3^k*n)=val n+2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,v3 _ (Nat.mul_pos (Nat.pow_pos (by decide)) h),ih]
    omega

/-- Physical meeting with the actual coefficients of both affine arms.
    Neither the clocks nor the number of sources are bounded. -/
def Link (x dx y dy : Nat) : Prop :=
  ∃ k l, orbit x k = orbit y l ∧
   2^l*(3^(oddCount x k)*dx) = 2^k*(3^(oddCount y l)*dy)

theorem shift {x d k : Nat} (o : oddCount (x+d) k=oddCount x k)
    (b : additive (x+d) k=additive x k) :
    2^k*orbit (x+d) k = 2^k*orbit x k + 3^(oddCount x k)*d := by
  rw [exact_book,exact_book,o,b,Nat.mul_add]
  omega

/-- Even two consecutive parameter values with the same physical books
    and meetings imply compatibility. No balance equation is an input. -/
theorem fromBooks {x dx y dy z w k l p q b c u v}
    (a : Path x k z p b u) (a' : Path (x+dx) k w p b u)
    (h : Path y l z q c v) (h' : Path (y+dy) l w q c v) : Link x dx y dy := by
  have left := shift (a'.2.1.trans a.2.1.symm) (a'.2.2.1.trans a.2.2.1.symm)
  have right := shift (h'.2.1.trans h.2.1.symm) (h'.2.2.1.trans h.2.2.1.symm)
  rw [a'.1,a.1] at left
  rw [h'.1,h.1] at right
  have L := congrArg (fun t => 2^l*t) left
  have R := congrArg (fun t => 2^k*t) right
  dsimp only at L R
  rw [Nat.mul_add,Nat.mul_left_comm (2^l) (2^k) w,Nat.mul_left_comm (2^l) (2^k) z] at L
  rw [Nat.mul_add] at R
  exact ⟨k,l,a.1.trans h.1.symm,Nat.add_left_cancel (L.symm.trans R)⟩

theorem invariant {x dx y dy : Nat} (a : 0<dx) (b : 0<dy)
    (link : Link x dx y dy) {s : Int} (h : Has x s) :
    ∃ t, Has y t ∧ s - (val dx : Int) = t - (val dy : Int) := by
  obtain ⟨k,l,meet,coeff⟩ := link
  have eq := congrArg val coeff
  rw [vp2 _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) a),
      vp2 _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) b),vp3 _ _ a,vp3 _ _ b] at eq
  have e := forward k h
  rw [meet] at e
  refine ⟨_,backward e,?_⟩
  unfold score
  omega

/-- A fixed origin parameter has slope d. Each intermediate index can
    use its own strictly positive slope, shared by its X and Y. -/
inductive Chain (y dy : Nat) : Nat → Nat → List Nat → Prop where
  | finish {x dx} (join : Link x dx y dy) : Chain y dy x dx []
  | step {x dx j e rest} (pos : 0<e) (first : Link x dx (X j) (3*e))
      (tail : Chain y dy (Y j) (27*e) rest) : Chain y dy x dx (j::rest)

def Route (a : Nat) (js : List Nat) := ∃ d : Nat, 0<d ∧ Chain (Y a) (27*d) (X a) (3*d) js
def Charge (a : Nat) (c : Int) : Prop :=
  ∀ s, Has (X a) s → ∃ t, Has (Y a) t ∧ s-t+4=c
def Nonneg (a : Nat) : Prop :=
  ∀ s, Has (X a) s → ∃ t, Has (Y a) t ∧ 0≤s-t+4

theorem gap (d : Nat) (h : 0<d) : val (27*d)=val (3*d)+4 := by
  have e := vp3 3 d h
  change val (27*d)=val d+6 at e
  rw [e,v3 d h]

theorem sumChain {y dy x dx js} (e : Chain y dy x dx js)
    (p : 0<dx) (q : 0<dy) (f : Nat → Int) (terms : ∀ j ∈ js, Charge j (f j))
    {s : Int} (h : Has x s) :
    ∃ t, Has y t ∧ s - (val dx : Int) - (t - (val dy : Int)) = (js.map f).sum := by
  induction e generalizing s with
  | finish link =>
    obtain ⟨t,ht,eq⟩ := invariant p q link h
    exact ⟨t,ht,by simp [eq]⟩
  | @step x dx j d rest pos first tail ih =>
    obtain ⟨u,hu,eq⟩ := invariant p (by omega) first h
    obtain ⟨v,hv,price⟩ := terms j (by simp) _ hu
    obtain ⟨t,ht,acc⟩ := ih (by omega) (fun n hn => terms n (List.mem_cons_of_mem j hn)) hv
    have := gap d pos
    refine ⟨t,ht,?_⟩
    rw [List.map_cons,List.sum_cons]
    omega

theorem additiveRule {a js} (r : Route a js) (f : Nat → Int)
    (terms : ∀ j ∈ js, Charge j (f j)) : Charge a (js.map f).sum := by
  obtain ⟨d,pos,chain⟩ := r
  intro s h
  obtain ⟨t,ht,eq⟩ := sumChain chain (by omega) (by omega) f terms h
  have := gap d pos
  exact ⟨t,ht,by omega⟩

theorem nonnegChain {y dy x dx js} (e : Chain y dy x dx js)
    (p : 0<dx) (q : 0<dy) (terms : ∀ j ∈ js, Nonneg j) {s : Int} (h : Has x s) :
    ∃ t, Has y t ∧ t - (val dy : Int) ≤ s - (val dx : Int) := by
  induction e generalizing s with
  | finish link =>
    obtain ⟨t,ht,eq⟩ := invariant p q link h
    exact ⟨t,ht,by omega⟩
  | @step x dx j d rest pos first tail ih =>
    obtain ⟨u,hu,eq⟩ := invariant p (by omega) first h
    obtain ⟨v,hv,price⟩ := terms j (by simp) _ hu
    obtain ⟨t,ht,acc⟩ := ih (by omega) (fun n hn => terms n (List.mem_cons_of_mem j hn)) hv
    have := gap d pos
    exact ⟨t,ht,by omega⟩

theorem compose {a js} (r : Route a js) (terms : ∀ j ∈ js, Nonneg j) : Nonneg a := by
  obtain ⟨d,pos,chain⟩ := r
  intro s h
  obtain ⟨t,ht,eq⟩ := nonnegChain chain (by omega) (by omega) terms h
  have := gap d pos
  exact ⟨t,ht,by omega⟩

end P53Balance
