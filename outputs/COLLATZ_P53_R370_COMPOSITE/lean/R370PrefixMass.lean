import R370PhysicalPrefix

namespace R370PrefixMass
open R370PhysicalPrefix
open R370PrefixTree (expect eval expect_words height)
open R370OccupationBridge (totalRat)
open R370FiniteWalk (words Word total)
open R370ReturnTail (survive square_horizon_tail)
open R370Multi (State)
open R370UnboundedExcursion (finish0)
open R370MeetingRoute (run)

def timeout (p : Payload) : ℚ := if 0<p.q.d then 1 else 0
def hit (p : Payload) : ℚ := if p.q=⟨0,0⟩ then 1 else 0
theorem timeout_nonneg (p : Payload) : 0≤timeout p := by unfold timeout; split <;> norm_num
theorem hit_nonneg (p : Payload) : 0≤hit p := by unfold hit; split <;> norm_num

theorem word_len (n : Nat) (w : Word) (hw : w∈words n) : w.length=n := by
  induction n generalizing w with
  | zero => simp [words] at hw; subst w; rfl
  | succ n ih =>
    simp only [words,List.mem_append,List.mem_map] at hw
    rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;> simp [ih _ hv]

theorem total_cast (n : Nat) (f : Word→Nat) :
    totalRat n (fun w=>(f w:ℚ))=(total n f:ℚ) := by
  unfold totalRat total
  induction words n with
  | nil => simp
  | cons w ws ih => simp [ih]

theorem total_congr_len (n : Nat) (f g : Word→ℚ)
    (h : ∀w,w.length=n→f w=g w) :
    totalRat n f=totalRat n g := by
  unfold totalRat
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  exact h w (word_len n w hw)

theorem exc_timeout_scaled (n : Nat) (p : Payload) :
    expect (excTree n p) timeout*(2:ℚ)^n=(survive n p.q:ℚ) := by
  rw [mul_comm,←expect_words p _ _ n (exc_height n p)]
  unfold survive
  rw [←total_cast]
  apply total_congr_len
  intro w hw
  unfold timeout
  rw [exc_eval_state n p p w hw]
  split <;> norm_num

theorem exc_timeout_bound (M n : Nat) (p : Payload)
    (bd : p.q.d≤M) (posM : 0<M) (hn : M^2≤n) :
    expect (excTree n p) timeout≤11*(p.q.d:ℚ)/M := by
  have h := square_horizon_tail M n p.q bd posM hn
  have hq : (M:ℚ)*(survive n p.q:ℚ)≤11*(2:ℚ)^n*(p.q.d:ℚ) := by exact_mod_cast h
  rw [←exc_timeout_scaled] at hq
  have hp : (0:ℚ)<(2:ℚ)^n := by positivity
  have hm : (0:ℚ)<M := by exact_mod_cast posM
  apply (le_div_iff₀ hm).mpr
  apply le_of_mul_le_mul_right _ hp
  calc
    expect (excTree n p) timeout*(M:ℚ)*(2:ℚ)^n =
      M*(expect (excTree n p) timeout*(2:ℚ)^n) := by ring
    _ ≤ 11*(2:ℚ)^n*p.q.d := hq
    _ = _ := by ring

theorem sum_nonneg (xs : List ℚ) (h : ∀x∈xs,0≤x) : 0≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    exact add_nonneg (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))

theorem sum_ge_member (xs : List ℚ) (v : ℚ) (hv : v∈xs) (h : ∀x∈xs,0≤x) :
    v≤xs.sum := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hv with h1|h1
    · rw [h1]; have hh := sum_nonneg xs (fun y hy=>h y (by simp [hy])); linarith
    · have hh := ih h1 (fun y hy=>h y (by simp [hy]))
      have hx := h x (by simp)
      linarith

theorem full_hit_bound (L b : Nat) (p : Payload) (hs : p.q=⟨0,(b:Int)⟩)
    (hb : 12*b≤L) :
    (1:ℚ)/(2:ℚ)^L≤expect (fullTree L p) hit := by
  obtain ⟨w,hw,hr⟩ := R370MeetingRoute.bounded_hit_word b L hb
  have hl := word_len L w hw
  have hval : hit (eval p (fullTree L p) w).1=1 := by
    unfold hit
    rw [full_eval_state L p p w hl,hs,hr,if_pos rfl]
  let xs := (words L).map (fun v=>hit (eval p (fullTree L p) v).1)
  have hm : (1:ℚ)∈xs := by
    unfold xs; exact List.mem_map.mpr ⟨w,hw,hval⟩
  have hnn : ∀x∈xs,0≤x := by
    intro x hx
    unfold xs at hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact hit_nonneg _
  have hx := sum_ge_member xs 1 hm hnn
  change (1:ℚ)≤totalRat L (fun v=>hit (eval p (fullTree L p) v).1) at hx
  rw [expect_words p _ _ L (full_height L p).le] at hx
  apply (div_le_iff₀ (by positivity : 0<(2:ℚ)^L)).mpr
  simpa only [mul_comm] using hx

theorem full_height_bound (L : Nat) (p : Payload) :
    All (fun t=>t.q.d≤p.q.d+L) (fullTree L p) := by
  induction L generalizing p with
  | zero => simp [fullTree,All]
  | succ L ih =>
    have h0 := R370UnboundedExcursion.child_height_le p.q false
    have h1 := R370UnboundedExcursion.child_height_le p.q true
    -- All monotonicity on leaves, independent of weights.
    have mono (t : R370PrefixTree.Tree Payload) (P S : Payload→Prop)
        (ht : All P t) (h : ∀x,P x→S x) : All S t := by
      induction t with
      | leaf x => exact h x ht
      | fork a b ha hb => exact ⟨ha ht.1,hb ht.2⟩
    rw [fullTree]
    constructor
    · apply mono _ _ _ (ih (adv p false))
      intro x hx
      change x.q.d≤(R370Multi.child p.q false.toNat).d+L at hx
      omega
    · apply mono _ _ _ (ih (adv p true))
      intro x hx
      change x.q.d≤(R370Multi.child p.q true.toNat).d+L at hx
      omega

end R370PrefixMass
