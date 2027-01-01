import MerCube325
import Mer503

/-! Scale separation for the cubic packing. All orbits are physical shortcut orbits.
L is a hypothetical *fixed* least failure. The upper endpoint top r varies. -/
namespace Cube503
open TerrasClock Mer326 Mer329 MerCube325
open scoped Classical
noncomputable section

def Least (L : ℕ) : Prop :=
  0 < L ∧ ¬ HitsOne L ∧ ∀ x, 0 < x → x < L → HitsOne x

def top (r : ℕ) := 2^(11*r+1)
def Ready (x : ℕ) := 38 ≤ Mer501.n x.log2 ∧ Mer501.P x = false
def dest (x : ℕ) := orbit x (Mer502.time x.log2)
def Survives (L x : ℕ) := ∀ t ≤ x.log2, L ≤ orbit x t

theorem leastOfFailure {z : ℕ} (p : 0 < z) (f : ¬ HitsOne z) :
    ∃ L, Least L := by
  have h : ∃ x, 0 < x ∧ ¬ HitsOne x := ⟨z,p,f⟩
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  intro x pos small
  by_contra no
  exact small.not_ge (Nat.find_min' h ⟨pos,no⟩)

theorem stays {L x : ℕ} (least : Least L) (pos : 0 < x) (no : ¬ HitsOne x) (s : ℕ) :
    L ≤ orbit x s ∧ ¬ HitsOne (orbit x s) := by
  have bad : ¬ HitsOne (orbit x s) := fun h => no ((orbitLabel hitsInvariant x s).mpr h)
  have p : 0 < orbit x s := by
    clear bad
    induction s with
    | zero => exact pos
    | succ s ih =>
      rw [orbit_succ]
      have h := Mer315.twice (orbit x s)
      have := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=orbit x s%2)) ih
      omega
  exact ⟨Nat.le_of_not_gt (fun h => bad (least.2.2 _ p h)),bad⟩

theorem squeeze {L x r : ℕ} (least : Least L) (pos : 0 < x) (no : ¬ HitsOne x)
    (hr : 0 < r) (below : x < top r) (good : Ready x) :
    L ≤ dest x ∧ dest x < 2^r ∧ ¬ HitsOne (dest x) := by
  obtain ⟨lo,miss⟩ := stays least pos no (Mer502.time x.log2)
  obtain ⟨_,_,cap⟩ := Mer503.terminal pos good.1 good.2
  have level : 2*12 ≤ 2^Mer501.n x.log2 :=
    Nat.le_trans (by decide : 2*12 ≤ 2^38) (Nat.pow_le_pow_right (by decide) good.1)
  have small : dest x ^ 12 < x := (cap 12 (by decide) level).1
  refine ⟨lo, Nat.lt_of_not_ge ?_,miss⟩
  intro ge
  have lim : top r ≤ (2^r)^12 := by
    unfold top
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (small.trans below).not_ge (lim.trans (Nat.pow_le_pow_left ge 12))

def fibre (r y : ℕ) := (Finset.range (top r)).filter (fun x => Ready x ∧ dest x = y)
def thick (L r : ℕ) := ∃ y, L ≤ y ∧ y < 2^r ∧ ¬ HitsOne y ∧
  2^(2*r) < (fibre r y).card
def blind (J x : ℕ) := ∀ j ≤ J, ¬ Ready (x+j)
def off (J : ℕ) (B : Finset ℕ) := B.filter (blind J)

-- Every block with at least one ready member can be charged to a distinct input.
theorem charge {L r J : ℕ} {B : Finset ℕ} (least : Least L) (hr : 0 < r)
    (blocks : Packed J (top r) B) (thin : ¬ thick L r) :
    B.card ≤ (off J B).card + 2^(3*r) := by
  let D := (Finset.range (2^r)).filter (fun y => L ≤ y ∧ ¬ HitsOne y)
  let U := D.biUnion (fibre r)
  have bound : U.card ≤ 2^(3*r) := by
    have dsize : D.card ≤ 2^r :=
      (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    calc
      U.card ≤ ∑ y ∈ D, (fibre r y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ D, 2^(2*r) := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨lt,lo,bad⟩ := Finset.mem_filter.mp hy
        exact Nat.le_of_not_gt fun big => thin ⟨y,lo,Finset.mem_range.mp lt,bad,big⟩
      _ = D.card * 2^(2*r) := by simp
      _ ≤ 2^r * 2^(2*r) := Nat.mul_le_mul_right _ dsize
      _ = 2^(3*r) := by rw [← pow_add,show r+2*r=3*r by omega]
  let S := B \ off J B
  have pick : ∀ n ∈ S, ∃ x, x ∈ U ∧ n ≤ x ∧ x ≤ n+J := by
    intro n hn
    obtain ⟨mem,skip⟩ := Finset.mem_sdiff.mp hn
    have ex : ∃ j ≤ J, Ready (n+j) := by
      by_contra! h
      exact skip (Finset.mem_filter.mpr ⟨mem,h⟩)
    obtain ⟨j,hj,h⟩ := ex
    obtain ⟨p,lt,no⟩ := blocks.1 n mem
    have low : n+j < top r := by omega
    obtain ⟨a,b,c⟩ := squeeze least (by omega) (no j hj) hr low h
    refine ⟨n+j,Finset.mem_biUnion.mpr ⟨dest (n+j),?_,?_⟩,by omega,by omega⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,a,c⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr low,h,rfl⟩
  let f := fun n => if h : n ∈ S then Classical.choose (pick n h) else 0
  have spec (n) (hn : n ∈ S) : f n ∈ U ∧ n ≤ f n ∧ f n ≤ n+J := by
    simp only [f,dif_pos hn]
    exact Classical.choose_spec (pick n hn)
  have card : S.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn f (fun n hn => (spec n hn).1)
    intro n hn m hm eq
    have a := (spec n hn).2
    have b := (spec m hm).2
    have p := blocks.2 n (Finset.mem_sdiff.mp hn).1 m (Finset.mem_sdiff.mp hm).1
    have q := blocks.2 m (Finset.mem_sdiff.mp hm).1 n (Finset.mem_sdiff.mp hn).1
    omega
  have sub : off J B ⊆ B := Finset.filter_subset _ _
  have split : S.card + (off J B).card = B.card := Finset.card_sdiff_add_card_eq_card sub
  omega

theorem gap {K r : ℕ} (hr : K+3 ≤ r) : K*(2*2^(3*r))^3 < top r := by
  have a : K < 2^r := (Nat.lt_two_pow_self (n:=K)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ < 2^r * (2 * 2^(3*r))^3 := Nat.mul_lt_mul_of_pos_right a (by positivity)
    _ = 2^(r+(1+3*r)*3) := by rw [pow_add 2 r, pow_mul 2 (1+3*r), pow_add 2 1, pow_one]
    _ ≤ top r := Nat.pow_le_pow_right (by decide) (by omega)

def residual (L J r K : ℕ) := ∃ S : Finset ℕ, Packed J (top r) S ∧
    top r ≤ 8*K*S.card^3 ∧ ∀ n ∈ S, blind J n ∧ ∀ j ≤ J, Survives L (n+j)

theorem fusion {L : ℕ} (least : Least L) (J : ℕ) :
    ∃ K r₀ : ℕ, 0<K ∧ ∀ r ≥ r₀, thick L r ∨ residual L J r K := by
  obtain ⟨K,N₀,hK,pack⟩ := manyBlocks least.1 least.2.1 J
  refine ⟨K,N₀+K+3,hK,?_⟩
  intro r hr
  have gt : N₀ ≤ top r := (Nat.lt_two_pow_self (n:=N₀)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨B,hB,big⟩ := pack _ gt
  by_cases heavy : thick L r
  · exact Or.inl heavy
  have bill := charge least (by omega) hB heavy
  have half : B.card ≤ 2*(off J B).card := by
    by_contra! h
    have low : B.card ≤ 2*2^(3*r) := by omega
    exact (gap (K:=K) (r:=r) (by omega)).not_ge
      (big.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left low 3)))
  refine Or.inr ⟨off J B,⟨fun n hn => hB.1 n (Finset.mem_filter.mp hn).1,
    fun n hn m hm => hB.2 n (Finset.mem_filter.mp hn).1 m (Finset.mem_filter.mp hm).1⟩,?_,?_⟩
  · exact big.trans ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left half 3)).trans
      (by rw [mul_pow]; exact le_of_eq (by ring)))
  · intro n hn
    obtain ⟨mem,b⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,_,no⟩ := hB.1 n mem
    exact ⟨b,fun j hj t _ => (stays least (by omega) (no j hj) t).1⟩

-- A maximal inequality at every prefix up to k, counted on a single period.
open Mer422 (total slope)

def Peak (k B W x : ℕ) := ∃ t ≤ k, B*4^t ≤ W*9^(oddCount x t)
def mark (k B W x : ℕ) : ℕ := if Peak k B W x then 1 else 0
def tally (k B W y D : ℕ) := total (2^k) (fun i => mark k B W (y+D*i))

theorem peel {B W : ℕ} (gt : W<B) (k y D i : ℕ) :
    mark (k+1) B W (y+D*(2*i)) =
    mark k (B*4) (W*9^(y%2)) (shortcut y+slope y D*i) := by
  have eq : Peak (k+1) B W (y+D*(2*i)) ↔
      Peak k (B*4) (W*9^(y%2)) (shortcut y+slope y D*i) := by
    constructor
    · rintro ⟨_|t,lo,b⟩
      · simp [oddCount] at b
        exact (gt.not_ge b).elim
      · refine ⟨t,by omega,?_⟩
        rwa [Mer422.digit, pow_succ' 4, pow_add, ← mul_assoc, ← mul_assoc W] at b
    · rintro ⟨t,lo,b⟩
      exact ⟨t+1,by omega,by
        rw [Mer422.digit,pow_succ' 4,pow_add,← mul_assoc,← mul_assoc W]
        exact b⟩
  simp only [mark,eq]

theorem maximal (k B W y D : ℕ) (odd : D%2=1) :
    B*4^k * tally k B W y D ≤ W*10^k := by
  induction k generalizing B W y D with
  | zero =>
    have e (x : ℕ) : Peak 0 B W x ↔ B≤W := by simp [Peak,oddCount]
    simp [tally,total,List.range_succ,mark,e]
    split <;> omega
  | succ k ih =>
    by_cases hit : B ≤ W
    · have eq (x : ℕ) : mark (k+1) B W x=1 :=
        if_pos ⟨0,Nat.zero_le _,by simpa [oddCount]⟩
      have all : tally (k+1) B W y D = 2^(k+1) := by
        unfold tally
        suffices ∀ n : ℕ, total n (fun i => mark (k+1) B W (y+D*i))=n from this _
        intro n
        induction n with
        | zero => rfl
        | succ n rec => rw [Mer422.succ,rec,eq]
      rw [all,mul_assoc,← mul_pow]
      exact Nat.mul_le_mul hit (Nat.pow_le_pow_left (by decide : 4*2≤10) _)
    · have gt := Nat.lt_of_not_ge hit
      have step (z : ℕ) := ih (B*4) (W*9^(z%2)) (shortcut z) (slope z D) (Mer422.slopeOdd z D odd)
      have sh (i : ℕ) : y+D*(2*i+1)=y+D+D*(2*i) := by rw [Nat.mul_succ]; omega
      have book := Nat.add_le_add (step y) (step (y+D))
      have factors : 9^(y%2) + 9^((y+D)%2) = 10 := by
        rcases Nat.mod_two_eq_zero_or_one y with h|h
        · rw [h,show (y+D)%2=1 by omega]; decide
        · rw [h,show (y+D)%2=0 by omega]; decide
      rw [← mul_add,← add_mul,← mul_add W,factors,mul_assoc W,← pow_succ' 10] at book
      unfold tally at *
      rw [pow_succ 2, mul_comm (2^k), Mer422.splitSum, pow_succ' 4, ← mul_assoc B]
      simp only [sh,peel gt]
      exact book

def High (k x : ℕ) := ∃ t ≤ k, 8^k ≤ (orbit x t)^2

theorem highPeak {k x : ℕ} (size : x<2^k) (h : High k x) : Peak k (2^k) 1 x := by
  obtain ⟨t,ht,large⟩ := h
  have eq : 2^(k-t)*2^t=2^k := by rw [← pow_add,Nat.sub_add_cancel ht]
  have lt := Mer476.upper t (2^(k-t)) x (by rwa [eq])
  have hi := large.trans (Nat.pow_le_pow_left lt.le 2)
  refine ⟨t,ht,?_⟩
  rw [one_mul]
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2^(k-t))^2 by positivity)
  calc
    _ = 2^k*(2^(k-t)*2^t)^2 := by rw [mul_pow,← pow_mul 2 t 2, mul_comm t 2,pow_mul 2 2,show (2:ℕ)^2=4 by rfl]; ac_rfl
    _ = 8^k := by rw [eq,← pow_succ' (2^k) 2,← pow_mul,mul_comm k,pow_mul]; rfl
    _ ≤ _ := by
      rw [mul_pow,← pow_mul (3:ℕ),mul_comm (oddCount x t) 2,pow_mul] at hi
      exact hi

theorem highUpper (k : ℕ) (S : Finset ℕ) (all : ∀ x∈S, x<2^k ∧ High k x) :
    128^k*S.card^3 ≤ 125^k*2^k := by
  have cap (n : ℕ) : ((Finset.range n).filter (Peak k (2^k) 1)).card =
      total n (fun i => mark k (2^k) 1 (0+1*i)) := by
    induction n with
    | zero => simp [total]
    | succ n rec =>
      rw [Mer422.succ,← rec,Finset.range_add_one]
      by_cases h : Peak k (2^k) 1 n <;> simp [Finset.filter_insert,mark,h]
  have sub : S ⊆ (Finset.range (2^k)).filter (Peak k (2^k) 1) := by
    intro x hx
    obtain ⟨a,b⟩ := all x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a,highPeak a b⟩
  have sz := Finset.card_le_card sub
  rw [cap] at sz
  have bound := (Nat.mul_le_mul_left (2^k*4^k) sz).trans (maximal k (2^k) 1 0 1 (by decide))
  rw [one_mul,← mul_pow] at bound
  have cube := Nat.pow_le_pow_left bound 3
  rw [mul_pow,← pow_mul, ← pow_mul 10,mul_comm k 3,pow_mul,pow_mul] at cube
  have e : (2*4:ℕ)^3=4*128 := by decide
  have f : (10:ℕ)^3=4*(125*2) := by decide
  rw [e,f,mul_pow,mul_pow,mul_pow, mul_assoc] at cube
  exact Nat.le_of_mul_le_mul_left cube (by positivity)

theorem highBlocks {k J : ℕ} {S : Finset ℕ}
    (disj : ∀ n ∈ S, ∀ m ∈ S, n<m → n+J<m)
    (pick : ∀ n ∈ S, ∃ x, n ≤ x ∧ x ≤ n+J ∧ x<2^k ∧ High k x) :
    128^k*S.card^3 ≤ 125^k*2^k := by
  let f := fun n => if h : n ∈ S then Classical.choose (pick n h) else 0
  have spec (n) (hn : n ∈ S) : n≤f n ∧ f n≤n+J ∧ f n<2^k ∧ High k (f n) := by
    simp only [f,dif_pos hn]
    exact Classical.choose_spec (pick n hn)
  have eq : (S.image f).card=S.card := by
    apply Finset.card_image_of_injOn
    intro n hn m hm same
    have a := spec n hn
    have b := spec m hm
    have p := disj n hn m hm
    have q := disj m hm n hn
    omega
  rw [← eq]
  apply highUpper
  intro x hx
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
  exact (spec n hn).2.2

-- Even one extreme excursion per disjoint block is incompatible with cubic packing.
theorem slowBlocks {L : ℕ} (least : Least L) (J R : ℕ) :
    ∃ k ≥ R, ∃ n, 0<n ∧ n+J<2^k ∧ ∀ j ≤ J, ¬HitsOne (n+j) ∧ ¬ High k (n+j) := by
  obtain ⟨K,N₀,_,pack⟩ := manyBlocks least.1 least.2.1 J
  let d := N₀+R+K+1
  let k := 125*d
  have lg : N₀ ≤ 2^k := le_trans Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_right (by decide) (by unfold k d; omega))
  obtain ⟨B,hB,big⟩ := pack _ lg
  refine ⟨k,by unfold k d; omega,?_⟩
  by_contra! no
  have pick : ∀ n ∈ B, ∃ x, n ≤ x ∧ x ≤ n+J ∧ x<2^k ∧ High k x := by
    intro n hn
    obtain ⟨p,lt,fail⟩ := hB.1 n hn
    obtain ⟨j,hj,h⟩ := no n p lt
    exact ⟨n+j,by omega,by omega,by omega,h (fail j hj)⟩
  have small := highBlocks hB.2 pick
  have gt : K*125^k < 128^k := by
    have u : K<2^d := Nat.lt_of_le_of_lt (by unfold d; omega) Nat.lt_two_pow_self
    calc
      _ < 2^d*125^k := Nat.mul_lt_mul_of_pos_right u (by positivity)
      _ = (2*125^125)^d := by unfold k; rw [pow_mul,mul_pow]
      _ ≤ (128^125)^d := Nat.pow_le_pow_left (by decide) _
      _ = 128^k := by unfold k; rw [pow_mul]
  have contra : 128^k*2^k ≤ (K*125^k)*2^k := calc
    _ ≤ 128^k*(K*B.card^3) := Nat.mul_le_mul_left _ big
    _ = K*(128^k*B.card^3) := Nat.mul_left_comm (128^k) K (B.card^3)
    _ ≤ _ := (Nat.mul_le_mul_left K small).trans_eq (mul_assoc K _ _).symm
  exact (Nat.mul_lt_mul_of_pos_right gt (by positivity : 0<(2:ℕ)^k)).not_ge contra

-- A family of *actual* rejected blocks, not merely a model of their density.
-- No claim of nonconvergence is made for any member.
theorem offset (b p R : ℕ) : ∃ d < 2^R, 2^R ∣ b+3^p*d+1 := by
  induction R with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ R ih =>
    obtain ⟨d,lt,w,hw⟩ := ih
    rw [pow_succ]
    have lift {x z : ℕ} (e : x=2^R*z) (even : z%2=0) : 2^R*2 ∣ x := by
      exact ⟨z/2, by rw [e,mul_assoc,show 2*(z/2)=z by omega]⟩
    rcases Nat.mod_two_eq_zero_or_one w with e|e
    · exact ⟨d, by omega,lift hw e⟩
    · have h := Mer315.odd3 p
      refine ⟨d+2^R,by omega,lift (z:=w+3^p) ?_ (by omega)⟩
      rw [mul_add,mul_add,← hw,mul_comm (3^p) (2^R)]
      omega

theorem oddRun {x d : ℕ} (h : 2^d ∣ x+1) : oddCount x d = d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    obtain ⟨w,hw⟩ := h
    rw [pow_succ',mul_assoc] at hw
    have odd : x%2=1 := by omega
    have f := shortcut_odd odd
    have dv : 2^d ∣ shortcut x + 1 := by
      refine ⟨w*3,?_⟩
      rw [← mul_assoc]
      omega
    have one : oddCount x 1=1 := by simp [oddCount,orbit,odd]
    rw [Nat.add_comm d 1,oddCount_add,one]
    change 1 + oddCount (shortcut x) d = _
    rw [ih dv]

theorem reject {x r : ℕ} (big : 32 ≤ r) (ht : x.log2=11*r)
    (many : 7*r ≤ oddCount x (11*r)) : Mer501.P x = true := by
  have pos : 0 < Mer501.n (11*r) := by
    have a := Mer501.upper (11*r)
    by_contra! h
    rw [show Mer501.n (11*r)=0 by omega] at a
    norm_num at a
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have excess (M : ℕ) (hm : 64 ≤ M) : Mer494.bad M (11*r) x = true := by
    apply decide_eq_true
    left
    calc
      (M+2)*(11*r) = ((M+2)*11)*r := by ring
      _ < (2*M*7)*r := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ 2*M*oddCount x (11*r) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ many
  unfold Mer501.P Mer491.triple Mer501.f
  rw [ht,hd]
  simp only [Mer498.blocks, Mer497.triple, Mer497.stage,
    excess _ (Mer498.margin_ge (d+1)), Bool.true_or]

theorem firstStretch {k L x r : ℕ} (h : k+L+32 ≤ r) (lo : 2^(11*r)≤x)
    (hi : x < top r) (dv : 2^(7*r) ∣ orbit x k+1) :
    Mer501.P x=true ∧ Survives L x ∧ 7*r ≤ oddCount x (11*r) := by
  have nz : x≠0 := (lt_of_lt_of_le (by positivity) lo).ne'
  have ht : x.log2=11*r := by
    have a := (Nat.le_log2 nz).mpr lo
    have b := (Nat.log2_lt nz).mpr (show x<2^(11*r+1) from hi)
    omega
  have many (t : ℕ) (late : k+7*r≤t) : 7*r≤oddCount x t := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le late
    rw [oddCount_add,oddCount_add x k,oddRun dv]
    omega
  have last := many (11*r) (by omega)
  refine ⟨reject (by omega) ht last,?_,last⟩
  intro t le
  have bound := (Mer479.locate (w:=orbit x t) (h:=11*r) (by omega : t≤11*r)
    ⟨lo,hi,rfl⟩).1
  unfold Mer479.M Mer478.p at bound
  apply le_trans _ bound
  have l := Nat.lt_two_pow_self (n:=L)
  by_cases late : k+7*r≤t
  · have c := many t late
    exact le_trans (le_trans l.le (Nat.pow_le_pow_right (by decide : 0<2)
      (show L≤oddCount x t by omega))) (le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _)
        (Nat.le_mul_of_pos_left _ (by positivity)))
  · exact le_trans (le_trans l.le (Nat.pow_le_pow_right (by decide : 0<2)
      (show L≤11*r-t by omega))) (Nat.le_mul_of_pos_right _ (by positivity))

def TestBlocks (L J r : ℕ) (S : Finset ℕ) : Prop :=
  (∀ n ∈ S, 2^(11*r) ≤ n ∧ n+J<top r ∧ ∀ j ≤ J,
    Mer501.P (n+j)=true ∧ Survives L (n+j) ∧ 7*r ≤ oddCount (n+j) (11*r)) ∧
  (∀ n ∈ S, ∀ m ∈ S, n<m → n+J<m)

set_option maxHeartbeats 800000 in
theorem obstruction (L J : ℕ) :
    ∃ k : ℕ, ∀ r ≥ k+J+L+32, ∃ S : Finset ℕ, TestBlocks L J r S ∧
      S.card=2^(4*r-k-1) ∧ 2^r * top r = 2^(3*k+4)*S.card^3 := by
  obtain ⟨a,k,b,p,ha,block⟩ := Mer327.block J
  refine ⟨k,?_⟩
  intro r hr
  obtain ⟨d,lt,dv⟩ := offset b p (7*r)
  let D := 2^(k+7*r)
  let C := 2^(4*r-k-1)
  let f (z : ℕ) := 2^(11*r)+a+2^k*d+2*D*z
  have dp : 0<D := by unfold D; positivity
  have dj : J<D := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  have base : a+2^k*d<D := by
    have e := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ,← pow_add] at e
    unfold D
    omega
  have step : 2*D*C=2^(11*r) := by
    unfold D C
    rw [← pow_succ',← pow_add,show k+7*r+1+(4*r-k-1)=11*r by omega]
  have sep (z w : ℕ) (e : z < w) : f z+J < f w := by
    have t := Nat.mul_le_mul_left (2*D) (Nat.succ_le_of_lt e)
    rw [Nat.mul_succ] at t
    unfold f
    omega
  have inj : Function.Injective f := by
    intro z w eq
    rcases lt_trichotomy z w with l|m|g
    · have := sep z w l; omega
    · exact m
    · have := sep w z g; omega
  let S := (Finset.range C).image f
  have card : S.card=C :=
    (Finset.card_image_of_injective _ inj).trans (Finset.card_range _)
  refine ⟨S,⟨?_,?_⟩,card,?_⟩
  · intro n hn
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    have fit := Nat.mul_le_mul_left (2*D) (Nat.succ_le_of_lt (Finset.mem_range.mp hz))
    rw [Nat.mul_succ, step] at fit
    have low : 2^(11*r) ≤ f z := by unfold f; omega
    have high : f z+J<top r := by unfold top f; rw [pow_succ]; omega
    refine ⟨low,high,?_⟩
    intro j hj
    apply firstStretch (k:=k) (by omega) (by omega) (by omega)
    have scale : 2^(11*r) = 2^k * (2^(7*r) * 2^(4*r-k)) := by
      rw [← pow_add,← pow_add,show k+(7*r+(4*r-k))=11*r by omega]
    have shape : f z + j = a+j+2^k*(d+2^(7*r)*(2^(4*r-k)+2*z)) := by
      unfold f D
      rw [scale,pow_add 2 k]
      ring
    rw [shape,block j hj]
    obtain ⟨w,hw⟩ := dv
    refine ⟨w+3^p*(2^(4*r-k)+2*z),?_⟩
    calc
      _ = (b+3^p*d+1) + 2^(7*r)*(3^p*(2^(4*r-k)+2*z)) := by ring
      _ = _ := by rw [hw,mul_add (2^(7*r)) w]
  · intro n hn m hm l
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hm
    exact sep z w (by
      rcases lt_trichotomy z w with e|e|e
      · exact e
      · subst w; omega
      · have := sep w z e; omega)
  · rw [card]
    unfold top C
    rw [← pow_mul,← pow_add,← pow_add,show r+(11*r+1)=3*k+4+(4*r-k-1)*3 by omega]

end
end Cube503

