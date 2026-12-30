import R370PrefixMass

namespace R370CycleLabels
open R370PhysicalPrefix
open R370PrefixTree (expect bind height expect_bind expect_const expect_add expect_scale)
open R370PrefixTree.Tree
open R370PrefixMass (timeout hit exc_timeout_bound)
open R370UnboundedExcursion (excursion_bound positive_return_bound)
open R370PotentialDrift
open R370Multi (State)

inductive Tag where
  | live | hit | lost
  deriving DecidableEq

structure Outcome where
  p : Payload
  tag : Tag

def classify (p : Payload) : Outcome :=
  if 0<p.q.d then ⟨p,.lost⟩
  else if p.q=⟨0,0⟩ then ⟨p,.hit⟩ else ⟨p,.live⟩

def good (o : Outcome) : Prop :=
  Valid o.p ∧
  (o.tag=.live → o.p.q.d=0 ∧ o.p.q≠⟨0,0⟩) ∧
  (o.tag=.hit → o.p.q=⟨0,0⟩) ∧
  (o.tag=.lost → 0<o.p.q.d)

def alive (o : Outcome) : ℚ := if o.tag=.live then 1 else 0
def loss (o : Outcome) : ℚ := if o.tag=.lost then 1 else 0
def success (o : Outcome) : ℚ := if o.tag=.hit then 1 else 0
def activeQ (o : Outcome) : ℚ := if o.tag=.live then o.p.Q else 0
def F (J : ℚ) (o : Outcome) : ℚ := activeQ o+J*alive o

theorem classify_payload (p : Payload) : (classify p).p=p := by
  unfold classify; split
  · rfl
  · split <;> rfl
theorem classify_good (p : Payload) (hp : Valid p) : good (classify p) := by
  unfold classify
  split
  · rename_i h; simp [good,h,hp]
  · rename_i h; split
    · rename_i h'; simp [good,h',hp]
    · rename_i h'; simp [good,h',hp,show p.q.d=0 by omega]
theorem classify_loss (p : Payload) : loss (classify p)=timeout p := by
  unfold classify loss timeout; split
  · rfl
  · split <;> rfl
theorem classify_success (p : Payload) : success (classify p)=hit p := by
  unfold classify success hit
  split
  · rename_i h; have hn : p.q≠⟨0,0⟩ := by intro hh; rw [hh] at h; simp at h
    simp [hn]
  · split <;> rfl
theorem classify_Q (p : Payload) (hp : Valid p) : activeQ (classify p)≤p.Q := by
  unfold classify activeQ
  split
  · simpa using hp.2.1
  · split
    · simpa using hp.2.1
    · simp
theorem mass_partition (o : Outcome) : alive o+loss o+success o=1 := by
  cases h:o.tag <;> simp [alive,loss,success,h]
theorem alive_le_one (o : Outcome) : alive o≤1 := by unfold alive; split <;> norm_num
theorem loss_nonneg (o : Outcome) : 0≤loss o := by unfold loss; split <;> norm_num
theorem F_nonneg (J : ℚ) (o : Outcome) (hJ : 0≤J) (ho : good o) : 0≤F J o := by
  have hq : 0≤activeQ o := by unfold activeQ; split <;> simp [ho.1.2.1]
  have ha : 0≤alive o := by unfold alive; split <;> norm_num
  exact add_nonneg hq (mul_nonneg hJ ha)

def finishTree (H : Nat) (p : Payload) : R370PrefixTree.Tree Outcome :=
  bind (excTree H p) (fun x=>leaf (classify x))

def positiveTree (H : Nat) (p : Payload) : R370PrefixTree.Tree Outcome :=
  fork (finishTree H (adv p false)) (finishTree H (adv p true))

theorem finish_height (H : Nat) (p : Payload) : height (finishTree H p)≤H := by
  unfold finishTree
  exact (R370PrefixTree.height_bind _ _ 0 (fun _=>Nat.le_refl _)).trans (by simpa using exc_height H p)
theorem finish_good (H : Nat) (p : Payload) (hp : Valid p) : All good (finishTree H p) :=
  all_bind Valid good _ _ (exc_valid H p hp) (fun x hx=>classify_good x hx)
theorem finish_realizes (H : Nat) (p : Payload) : Realizes (fun o=>o.p.q) (finishTree H p) p.q := by
  unfold finishTree
  apply realizes_bind Payload.q _ _ _ _ (exc_realizes H p)
  intro x
  change (classify x).p.q=x.q
  rw [classify_payload]
theorem finish_loss (H : Nat) (p : Payload) :
    expect (finishTree H p) loss=expect (excTree H p) timeout := by
  rw [finishTree,expect_bind]
  simp only [expect,classify_loss]
theorem finish_Q (H : Nat) (p : Payload) (hp : Valid p) :
    expect (finishTree H p) activeQ≤p.Q+31920 := by
  rw [finishTree,expect_bind]
  simp only [expect]
  exact (all_expect_le Valid _ _ _ (exc_valid H p hp) classify_Q).trans
    (by rw [exc_Q]; exact excursion_bound H p.q p.Q hp.2.1 hp.2.2)

theorem positive_height (H : Nat) (p : Payload) : height (positiveTree H p)≤H+1 := by
  simp only [positiveTree,height]
  have h0 := finish_height H (adv p false)
  have h1 := finish_height H (adv p true)
  omega
theorem positive_good (H : Nat) (p : Payload) (hp : Valid p) : All good (positiveTree H p) :=
  ⟨finish_good _ _ (adv_valid _ _ hp),finish_good _ _ (adv_valid _ _ hp)⟩
theorem positive_realizes (H : Nat) (p : Payload) :
    Realizes (fun o=>o.p.q) (positiveTree H p) p.q :=
  ⟨finish_realizes _ _,finish_realizes _ _⟩

theorem positive_Q (H : Nat) (p : Payload) (hp : Valid p) (hd : p.q.d=0) :
    expect (positiveTree H p) activeQ≤(99:ℚ)/100*p.Q+31921 := by
  have h0 := finish_Q H (adv p false) (adv_valid _ _ hp)
  have h1 := finish_Q H (adv p true) (adv_valid _ _ hp)
  have hm := mean_renew p.q p.Q hp.2.1
  have hw : weight p.q=1 := by simp [weight,hd]
  rw [hw] at hm
  simp only [adv,Bool.toNat_false,Bool.toNat_true] at h0 h1
  simp only [positiveTree,expect,adv,Bool.toNat_false,Bool.toNat_true]
  linarith

theorem positive_loss (M H : Nat) (p : Payload) (hd : p.q.d=0)
    (hM : 0<M) (hH : M^2≤H) :
    expect (positiveTree H p) loss≤11/(M:ℚ) := by
  have h0 := R370UnboundedExcursion.child_height_le p.q false
  have h1 := R370UnboundedExcursion.child_height_le p.q true
  have hb0 : (adv p false).q.d≤1 := by simpa [adv,hd] using h0
  have hb1 : (adv p true).q.d≤1 := by simpa [adv,hd] using h1
  have h0' := exc_timeout_bound M H (adv p false) (by omega) hM hH
  have h1' := exc_timeout_bound M H (adv p true) (by omega) hM hH
  have hm : 0<(M:ℚ) := by exact_mod_cast hM
  have hc0 : ((adv p false).q.d:ℚ)≤1 := by exact_mod_cast hb0
  have hc1 : ((adv p true).q.d:ℚ)≤1 := by exact_mod_cast hb1
  have hx0 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc0 (by norm_num : (0:ℚ)≤11)) hm.le
  have hx1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 (by norm_num : (0:ℚ)≤11)) hm.le
  simp only [mul_one] at hx0 hx1
  simp only [positiveTree,expect,finish_loss]
  linarith

def trialTree (L H : Nat) (p : Payload) : R370PrefixTree.Tree Outcome :=
  bind (fullTree L p) (finishTree H)

theorem trial_height (L H : Nat) (p : Payload) : height (trialTree L H p)≤L+H := by
  unfold trialTree
  have hh := R370PrefixTree.height_bind (fullTree L p) (finishTree H) H (finish_height H)
  rwa [full_height] at hh
theorem trial_good (L H : Nat) (p : Payload) (hp : Valid p) : All good (trialTree L H p) :=
  all_bind Valid good _ _ (full_valid L p hp) (finish_good H)
theorem trial_realizes (L H : Nat) (p : Payload) : Realizes (fun o=>o.p.q) (trialTree L H p) p.q :=
  realizes_bind Payload.q _ _ _ _ (full_realizes L p) (finish_realizes H)
theorem trial_Q (L H : Nat) (p : Payload) (hp : Valid p) :
    expect (trialTree L H p) activeQ≤p.Q+(L:ℚ)+31920 := by
  rw [trialTree,expect_bind]
  have h := all_expect_le Valid (fullTree L p) _ (fun x=>x.Q+31920)
    (full_valid L p hp) (finish_Q H)
  rw [expect_add,expect_const] at h
  have hf := full_Q_bound L p hp
  linarith

theorem trial_loss (L M H : Nat) (p : Payload) (hd : p.q.d=0)
    (hLM : L≤M) (hM : 0<M) (hH : M^2≤H) :
    expect (trialTree L H p) loss≤11*(L:ℚ)/M := by
  rw [trialTree,expect_bind]
  have h := all_expect_le (fun x=>x.q.d≤p.q.d+L) (fullTree L p) (fun x=>expect (finishTree H x) loss)
    (fun _=>11*(L:ℚ)/M) (R370PrefixMass.full_height_bound L p) ?_
  · simpa only [expect_const] using h
  · intro x hx
    change expect (finishTree H x) loss≤11*(L:ℚ)/M
    rw [finish_loss]
    have hb : x.q.d≤L := by omega
    apply (exc_timeout_bound M H x (by omega) hM hH).trans
    have hh : (x.q.d:ℚ)≤(L:ℚ) := by exact_mod_cast hb
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (by exact_mod_cast hM.le)

theorem finish_hit_ge (H : Nat) (p : Payload) :
    hit p≤expect (finishTree H p) success := by
  unfold hit
  split
  · rename_i h
    have hd : p.q.d=0 := by rw [h]
    have he : excTree H p=leaf p := by cases H <;> simp [excTree,hd]
    rw [finishTree,he]
    change (1:ℚ)≤success (classify p)
    rw [classify_success]; unfold hit; rw [if_pos h]
  · have hh := R370PrefixTree.expect_mono (finishTree H p) (fun _=>0) success
      (fun x=>by unfold success; split <;> norm_num)
    simpa only [expect_const] using hh

theorem trial_success (L H b : Nat) (p : Payload) (hs : p.q=⟨0,(b:Int)⟩)
    (hb : 12*b≤L) :
    (1:ℚ)/(2:ℚ)^L≤expect (trialTree L H p) success := by
  rw [trialTree,expect_bind]
  exact (R370PrefixMass.full_hit_bound L b p hs hb).trans
    (R370PrefixTree.expect_mono _ _ _ (finish_hit_ge H))

end R370CycleLabels
