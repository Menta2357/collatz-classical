import Mer329
import Mathlib.Tactic.FinCases

/-! Conditional lower bound in integer form. The only assumption in the main
    theorem is a positive input which never visits 1. -/
namespace MerCube325
open Mer326 Mer329 TerrasClock
open scoped Classical
noncomputable section

def Root (x : Nat) : Prop :=
  0 < x ∧ x % 2 = 1 ∧ x % 3 ≠ 0 ∧ ¬ HitsOne x

theorem rootOfUnit (x : Nat) (unit : x % 3 ≠ 0) (bad : ¬ HitsOne x) :
    ∃ r, Root r := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases odd : x % 2 = 1
    · exact ⟨x, by omega, odd, unit, bad⟩
    · have eq : shortcut x = x/2 := by simp [shortcut, odd]
      apply ih (x/2) (by omega) (by omega)
      rw [← eq]
      exact fun yes => bad ((hitsInvariant x).mpr yes)

theorem rootOfFailure (x : Nat) (pos : 0 < x) (bad : ¬ HitsOne x) :
    ∃ r, Root r :=
  rootOfUnit (orbit x x) (laterUnit x pos)
    (fun yes => bad ((orbitLabel hitsInvariant x x).mpr yes))

theorem oddUnique {x y a b : Nat} (hx : x%2=1) (hy : y%2=1)
    (eq : 2^a*x=2^b*y) : a=b ∧ x=y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using eq
    | succ b => rw [pow_zero, one_mul, pow_succ', Nat.mul_assoc] at eq; omega
  | succ a ih =>
    cases b with
    | zero => rw [pow_zero, one_mul, pow_succ', Nat.mul_assoc] at eq; omega
    | succ b =>
      rw [pow_succ',pow_succ',Nat.mul_assoc,Nat.mul_assoc 2 (2^b)] at eq
      obtain ⟨h,g⟩ := ih (b:=b) (by omega)
      exact ⟨congrArg Nat.succ h,g⟩

-- d is the number of halvings *after* the first odd step.
def d (r : Nat) (i : Fin 4) : Nat :=
  let t := if i.val%2=0 then
    (if r=1 ∨ r=4 then 1 else if r=5 then 2 else if r=7 then 3 else 0)
    else (if r=1 then 3 else if r=2 then 2 else if r=4 ∨ r=7 then 5 else 4)
  t + 6*(i.val/2)

def c (i : Fin 4) : Nat :=
  if i.val=0 then 2 else if i.val=1 then 3 else if i.val=2 then 8 else 12

set_option maxHeartbeats 800000 in
theorem table : ∀ r : Fin 9, r.val%3≠0 → ∀ i : Fin 4,
    ((2^(d r.val i+1)*r.val)%9=4 ∨ (2^(d r.val i+1)*r.val)%9=7) ∧
    2^(d r.val i+1)<3*c i^3 ∧
    ∀ j : Fin 4, d r.val i=d r.val j → i=j := by decide

def child (x : Nat) (i : Fin 4) : Nat := 2^(d (x%9) i+1)*x/3

theorem childSpec {x : Nat} (hx : Root x) (i : Fin 4) :
    Root (child x i) ∧ child x i < c i^3*x ∧
    3*child x i+1 = 2^(d (x%9) i+1)*x := by
  obtain ⟨pos,_,unit,bad⟩ := hx
  let e := d (x%9) i
  let y := child x i
  have unit9 : (x%9)%3≠0 := by rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9)]; exact unit
  have tab := table ⟨x%9,by omega⟩ unit9 i
  have res : 2^(e+1)*x%9=4 ∨ 2^(e+1)*x%9=7 := by
    have modEq : 2^(e+1)*x%9=2^(e+1)*(x%9)%9 := by
      exact (Nat.mul_mod_mod _ _ _).symm
    rw [modEq]
    exact tab.1
  have twice : 2^(e+1)*x = 2*(2^e*x) := by rw [pow_succ', Nat.mul_assoc]
  have defy : y = 2^(e+1)*x/3 := rfl
  have form : 3*y+1=2^(e+1)*x := by omega
  have odd : y%2=1 := by omega
  have step : shortcut y=2^e*x := by rw [shortcut,if_pos odd]; omega
  have dest : orbit y (1+e)=x := by
    rw [orbit_add]
    change orbit (shortcut y) e=x
    rw [step,halve]
  have bound : 2^(e+1)*x<3*(c i^3*x) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right tab.2.1 pos
  exact ⟨⟨by change 0<y; omega,odd,by change y%3≠0; omega,
    fun yes => bad (dest ▸ (orbitLabel hitsInvariant y (1+e)).mp yes)⟩,
    by change y < c i^3*x; omega,form⟩

theorem uniqueChild {x y : Nat} {i j : Fin 4} (hx : Root x) (hy : Root y)
    (eq : child x i = child y j) : x=y ∧ i=j := by
  have a := (childSpec hx i).2.2
  rw [eq,(childSpec hy j).2.2] at a
  obtain ⟨e,g⟩ := oddUnique hx.2.1 hy.2.1 a.symm
  subst y
  have unit := hx.2.2.1
  have unit9 : (x%9)%3≠0 := by rw [Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9)]; exact unit
  exact ⟨rfl,(table ⟨x%9,by omega⟩ unit9 i).2.2 j (Nat.succ.inj e)⟩

def roots (X : Nat) : Finset Nat := (Finset.range X).filter Root
def F (X : Nat) : Nat := (roots X).card
def cut (X : Nat) (i : Fin 4) : Nat := (X+(c i^3-1))/(c i^3)

theorem cutSpec (X : Nat) (i : Fin 4) :
    X ≤ c i^3 * cut X i ∧ (∀ x < cut X i, c i^3*x<X) ∧
    (∀ r : Nat, 0<r → 1728*r<X → r < cut X i ∧ cut X i<X) := by
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> norm_num [cut,c] <;> omega
  · intro x hx
    fin_cases i <;> norm_num [cut,c] at hx ⊢ <;> omega
  · intro r hr hrx
    fin_cases i <;> norm_num [cut,c] <;> omega

theorem recurrence (X : Nat) :
    F (cut X 0) + F (cut X 1) + F (cut X 2) + F (cut X 3) ≤ F X := by
  let A (i : Fin 4) := (roots (cut X i)).image (fun x => child x i)
  have size (i : Fin 4) : (A i).card = F (cut X i) := by
    apply Finset.card_image_of_injOn
    intro x hx y hy eq
    exact (uniqueChild (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 eq).1
  have incl (i : Fin 4) : A i ⊆ roots X := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b,h⟩ := Finset.mem_filter.mp hx
    have s := childSpec h i
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (s.2.1.trans ((cutSpec X i).2.1 x (Finset.mem_range.mp b))),s.1⟩
  have sep (i j : Fin 4) (ne : i≠j) : Disjoint (A i) (A j) := by
    apply Finset.disjoint_left.mpr
    intro y hy gy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp gy
    exact ne (uniqueChild (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2 eq.symm).2
  have all : A 0 ∪ A 1 ∪ A 2 ∪ A 3 ⊆ roots X :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (incl 0) (incl 1))
      (incl 2)) (incl 3)
  have h := Finset.card_le_card all
  have d2 : Disjoint (A 0 ∪ A 1) (A 2) :=
    Finset.disjoint_union_left.mpr ⟨sep _ _ (by decide),sep _ _ (by decide)⟩
  have d3 : Disjoint (A 0 ∪ A 1 ∪ A 2) (A 3) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨sep _ _ (by decide),sep _ _ (by decide)⟩,sep _ _ (by decide)⟩
  rw [Finset.card_union_of_disjoint d3,Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint (sep 0 1 (by decide)),size,size,size,size] at h
  exact h

theorem rootCube {r : Nat} (hr : Root r) (X : Nat) (lt : r<X) :
    X ≤ 1728*r*(F X)^3 := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases low : X ≤ 1728*r
    · have one : 0<F X := Finset.card_pos.mpr
        ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,hr⟩⟩
      exact low.trans (Nat.le_mul_of_pos_right _ (by positivity))
    by_contra failGoal
    have small (i : Fin 4) : F X < c i * F (cut X i) := by
      obtain ⟨le,_,shrink⟩ := cutSpec X i
      obtain ⟨l,u⟩ := shrink r hr.1 (by omega)
      by_contra! h
      apply failGoal
      calc
        X ≤ c i^3 * cut X i := le
        _ ≤ c i^3 * (1728*r*(F (cut X i))^3) :=
          Nat.mul_le_mul_left _ (ih _ u l)
        _ = 1728*r*(c i * F (cut X i))^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)
    have a : F X < 2*F (cut X 0) := small 0
    have b : F X < 3*F (cut X 1) := small 1
    have g : F X < 8*F (cut X 2) := small 2
    have h : F X < 12*F (cut X 3) := small 3
    have cnt := recurrence X
    omega

-- A uniform, finite steering budget, independent of the chosen bad root.
theorem steer (p b : Nat) (hb : 0<p → b%3≠0) :
    ∃ E : Nat, ∀ x : Nat, x%3≠0 →
      ∃ e u : Nat, b≤e ∧ e≤E ∧ b+3^p*u=2^e*x := by
  have bounded (m : Nat) : ∃ E : Nat, ∀ s < m, s%3≠0 →
      ∃ e u : Nat, b≤e ∧ e≤E ∧ b+3^p*u=2^e*s := by
    induction m with
    | zero => exact ⟨0,fun s lt => (Nat.not_lt_zero s lt).elim⟩
    | succ m ih =>
      obtain ⟨E,h⟩ := ih
      by_cases good : m%3≠0
      · obtain ⟨z,v,lb,eq⟩ := Mer328.direct p b m b good hb
        refine ⟨max E z,?_⟩
        intro s ls hs
        by_cases same : s=m
        · subst s
          exact ⟨z,v,lb,le_max_right _ _,eq⟩
        obtain ⟨e,u,f,g,a⟩ := h s (by omega) hs
        exact ⟨e,u,f,g.trans (le_max_left _ _),a⟩
      exact ⟨E,fun s ls hs => h s (by omega) hs⟩
  let R := 3^(p+1)
  obtain ⟨E,h⟩ := bounded R
  refine ⟨E,?_⟩
  intro x hx
  have splitx : x%R+R*(x/R)=x := Nat.mod_add_div x R
  have unit : (x%R)%3≠0 := by
    have div : 3 ∣ R := ⟨3^p,pow_succ' _ _⟩
    rw [Nat.mod_mod_of_dvd x div]
    exact hx
  obtain ⟨e,u,f,g,a⟩ := h (x%R) (Nat.mod_lt _ (by unfold R; positivity)) unit
  refine ⟨e,u+2^e*3*(x/R),f,g,?_⟩
  calc
    _ = b+3^p*u+2^e*(R*(x/R)) := by unfold R; ring
    _ = _ := by rw [a,← Nat.mul_add,splitx]

def Tile (J k N x n : Nat) : Prop :=
  0<n ∧ n+J<N ∧ ∃ e : Nat, ∀ j ≤ J, orbit (n+j) k=2^e*x

theorem tileFamily (J : Nat) :
    ∃ C k : Nat, 0<C ∧ ∀ x : Nat, Root x → ∃ n, Tile J k (C*x) x n := by
  obtain ⟨a,k,b,p,_,hb,block⟩ := Mer327.blockUnit J
  obtain ⟨E,all⟩ := steer p b hb
  refine ⟨a+J+1+2^k*2^E,k,by omega,?_⟩
  intro x hx
  obtain ⟨e,u,lb,ub,eq⟩ := all x hx.2.2.1
  have below := (Nat.lt_two_pow_self (n:=e)).trans_le
    (Nat.le_mul_of_pos_right _ hx.1)
  have hu : 0<u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at eq
    omega
  have limit : u≤2^E*x := by
    calc
      u ≤ 3^p*u := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2^e*x := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ub)
  refine ⟨a+2^k*u,by positivity,?_,e,?_⟩
  · have l := Nat.mul_le_mul_left (2^k) limit
    calc
      _ < (a+J+1)+2^k*(2^E*x) := by omega
      _ ≤ (a+J+1)*x+2^k*(2^E*x) := Nat.add_le_add_right
        (Nat.le_mul_of_pos_right _ hx.1) _
      _ = _ := by ring
  · intro j hj
    rw [show a+2^k*u+j=a+j+2^k*u by omega,block j hj u,eq]

theorem overlap {J k N M x y n m : Nat} (hx : Root x) (hy : Root y)
    (a : Tile J k N x n) (b : Tile J k M y m) {i j : Nat}
    (hi : i≤J) (hj : j≤J) (same : n+i=m+j) : x=y := by
  obtain ⟨e,h⟩ := a.2.2
  obtain ⟨f,g⟩ := b.2.2
  have eq := h i hi
  rw [same,g j hj] at eq
  exact (oddUnique hx.2.1 hy.2.1 eq.symm).2

def Packed (J N : Nat) (B : Finset Nat) : Prop :=
  (∀ n ∈ B, 0<n ∧ n+J<N ∧ ∀ j ≤ J, ¬HitsOne (n+j)) ∧
  (∀ n ∈ B, ∀ m ∈ B, n<m → n+J<m)

theorem packing (J : Nat) : ∃ C : Nat, 0<C ∧ ∀ N : Nat,
    ∃ B : Finset Nat, Packed J N B ∧ B.card=F (N/C+1) := by
  obtain ⟨C,k,hC,h⟩ := tileFamily J
  refine ⟨C,hC,?_⟩
  intro N
  let S := roots (N/C+1)
  have mem (x : Nat) (hx : x∈S) : Root x := (Finset.mem_filter.mp hx).2
  let f (x : Nat) := if t : x∈S then Classical.choose (h x (mem x t)) else 0
  have til (x : Nat) (hx : x∈S) : Tile J k (C*x) x (f x) := by
    dsimp only [f]
    rw [dif_pos hx]
    exact Classical.choose_spec (h x (mem x hx))
  refine ⟨S.image f,⟨?_,?_⟩,?_⟩
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨l,u,e,g⟩ := til x hx
    have bound : C*x≤N := (Nat.mul_le_mul_left C
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hx).1))).trans
      (Nat.mul_div_le N C)
    refine ⟨l,u.trans_le bound,?_⟩
    intro j hj yes
    have meet : orbit (f x+j) (k+e)=x := by rw [orbit_add,g j hj,halve]
    have hit := (orbitLabel hitsInvariant (f x+j) (k+e)).mp yes
    rw [meet] at hit
    exact (mem x hx).2.2.2 hit
  · intro n hn m hm lt
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
    by_contra! ge
    have same := overlap (mem x hx) (mem y hy) (til x hx) (til y hy)
      (i:=f y-f x) (j:=0) (by omega) (by omega) (by omega)
    exact lt.ne (congrArg f same)
  · apply Finset.card_image_of_injOn
    intro x hx y hy eq
    exact overlap (mem x hx) (mem y hy) (til x hx) (til y hy)
      (i:=0) (j:=0) (by omega) (by omega) (congrArg (fun z => z+0) eq)

-- No real-power rounding: #B ≥ (N / K)^(1/3) as an integer inequality.
theorem manyBlocks {x : Nat} (pos : 0<x) (bad : ¬ HitsOne x) (J : Nat) :
    ∃ K N₀ : Nat, 0<K ∧ ∀ N ≥ N₀, ∃ B : Finset Nat,
      Packed J N B ∧ N ≤ K*B.card^3 := by
  obtain ⟨r,hr⟩ := rootOfFailure x pos bad
  obtain ⟨C,hC,tiles⟩ := packing J
  have rp := hr.1
  refine ⟨C*(1728*r),r*C,by positivity,?_⟩
  intro N ge
  obtain ⟨B,hB,number⟩ := tiles N
  have lt : r<N/C+1 := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hC).mpr ge)
  have upper : N≤C*(N/C+1) := by
    have a := Nat.mod_add_div N C
    have b := Nat.mod_lt N hC
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨B,hB,?_⟩
  rw [number,Nat.mul_assoc C]
  exact upper.trans (Nat.mul_le_mul_left C (rootCube hr _ lt))

-- Finite certificates can vary with N. Each positive answer must be sound.
def SparseMiss : Prop :=
  ∃ J : Nat, ∀ K N₀ : Nat, 0<K → ∃ N ≥ N₀, ∃ Q : Nat → Prop,
    (∀ n < N, Q n → HitsOne n) ∧
    ∀ B : Finset Nat,
      (∀ n ∈ B, 0<n ∧ n+J<N ∧ ∀ j ≤ J, ¬Q (n+j)) →
      (∀ n ∈ B, ∀ m ∈ B, n<m → n+J<m) → K*B.card^3<N

theorem universalOfSparse (h : SparseMiss) :
    ∀ x : Nat, 0<x → HitsOne x := by
  obtain ⟨J,g⟩ := h
  intro x pos
  by_contra bad
  obtain ⟨K,N₀,p,f⟩ := manyBlocks pos bad J
  obtain ⟨N,ge,Q,sound,small⟩ := g K N₀ p
  obtain ⟨B,blocks,large⟩ := f N ge
  apply large.not_gt
  refine small B ?_ blocks.2
  intro n hn
  obtain ⟨positive,endpt,no⟩ := blocks.1 n hn
  exact ⟨positive,endpt,fun j hj yes => no j hj (sound (n+j) (by omega) yes)⟩

end
end MerCube325
