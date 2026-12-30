import R370CycleLabels
import Mathlib.Algebra.Order.Archimedean.Basic

namespace R370CycleIteration
open R370PhysicalPrefix
open R370CycleLabels
open R370PrefixTree (expect height bind expect_bind expect_const expect_add expect_scale expect_mono)
open R370PrefixTree.Tree
open R370PotentialDrift
open R370PhysicalMajorant (separation)
open R370Multi (State)
open R370RenewalScalar

def threshold : ℚ := 3300000
def maxL : Nat := 12*3300000^2
def prob (L : Nat) : ℚ := 1/(2:ℚ)^L

theorem small_B (p : Payload) (hp : Valid p) (hd : p.q.d=0)
    (hQ : p.Q≤threshold) :
    ∃ b : Nat, p.q=⟨0,(b:Int)⟩ ∧ 12*b≤maxL := by
  let b := p.q.B.toNat
  have hb : 0≤p.q.B := hp.1 hd
  have hB : p.q.B=(b:Int) := by unfold b; omega
  have hstate : p.q=⟨0,(b:Int)⟩ := by cases h:p.q; simp_all
  refine ⟨b,hstate,?_⟩
  have hbq : 0≤(p.q.B:ℚ) := by exact_mod_cast hb
  have hsep := hp.2.2
  simp [potentialSq,weight,separation,hd,abs_of_nonneg hbq] at hsep
  have hb' : (p.q.B:ℚ)=(b:ℚ) := by exact_mod_cast hB
  rw [hb'] at hsep
  have hq := hp.2.1
  have ht : p.Q≤(3300000:ℚ) := hQ
  have hsq : p.Q*p.Q≤(3300000:ℚ)*3300000 :=
    mul_le_mul ht ht hq (by norm_num)
  have he : (b:ℚ)≤(3300000:ℚ)^2 := by rw [pow_two] at hsep ⊢; exact hsep.trans hsq
  have hn : b≤3300000^2 := by exact_mod_cast he
  exact Nat.mul_le_mul_left 12 hn

def cycle (L H : Nat) (o : Outcome) : R370PrefixTree.Tree Outcome :=
  if o.tag=.live then
    if o.p.Q≤threshold then trialTree L H o.p else positiveTree H o.p
  else leaf o

theorem cycle_good (L H : Nat) (o : Outcome) (ho : good o) :
    All good (cycle L H o) := by
  unfold cycle
  split
  · split
    · exact trial_good _ _ _ ho.1
    · exact positive_good _ _ ho.1
  · exact ho

theorem cycle_realizes (L H : Nat) (o : Outcome) :
    Realizes (fun x=>x.p.q) (cycle L H o) o.p.q := by
  unfold cycle
  split
  · split
    · exact trial_realizes _ _ _
    · exact positive_realizes _ _
  · rfl

theorem cycle_height (L H : Nat) (o : Outcome) :
    height (cycle L H o)≤L+H+1 := by
  unfold cycle
  split
  · split
    · exact (trial_height _ _ _).trans (by omega)
    · exact (positive_height _ _).trans (by omega)
  · simp [height]

theorem expect_F (J : ℚ) (t : R370PrefixTree.Tree Outcome) :
    expect t (F J)=expect t activeQ+J*expect t alive := by
  unfold F; rw [expect_add,expect_scale]
theorem expect_alive_le (t : R370PrefixTree.Tree Outcome) : expect t alive≤1 := by
  have h := expect_mono t alive (fun _=>1) alive_le_one
  rwa [expect_const] at h

theorem expect_partition (t : R370PrefixTree.Tree Outcome) :
    expect t alive+expect t loss+expect t success=1 := by
  rw [←expect_add,←expect_add]
  have h : (fun o=>alive o+loss o+success o)=(fun _=>1) := by funext o; exact mass_partition o
  rw [h,expect_const]

theorem expect_loss_nonneg (t : R370PrefixTree.Tree Outcome) : 0≤expect t loss := by
  have h := expect_mono t (fun _=>0) loss loss_nonneg
  rwa [expect_const] at h

theorem cycle_drift (L H : Nat) (J : ℚ) (o : Outcome) (ho : good o)
    (hL : maxL≤L) (hJ : 0≤J) (hprice : (L:ℚ)+31921≤J*prob L) :
    expect (cycle L H o) (F J)+alive o≤F J o := by
  by_cases hl : o.tag=.live
  · have hd := (ho.2.1 hl).1
    rw [cycle,if_pos hl]
    by_cases hQ : o.p.Q≤threshold
    · rw [if_pos hQ,expect_F]
      obtain ⟨b,hs,hb⟩ := small_B o.p ho.1 hd hQ
      have hhit := trial_success L H b o.p hs (hb.trans hL)
      have hpart := expect_partition (trialTree L H o.p)
      have hloss := expect_loss_nonneg (trialTree L H o.p)
      have ha : expect (trialTree L H o.p) alive≤1-prob L := by
        unfold prob; linarith
      have hq := trial_Q L H o.p ho.1
      have hp : (L:ℚ)+31920+1≤J*prob L := by linarith
      have res := small_drift o.p.Q J ((L:ℚ)+31920) (prob L) _ _ hJ hp (by linarith) ha
      simpa [F,activeQ,alive,hl] using res
    · rw [if_neg hQ,expect_F]
      have hq := positive_Q H o.p ho.1 hd
      have ha := expect_alive_le (positiveTree H o.p)
      have ht : (3300000:ℚ)<o.p.Q := lt_of_not_ge hQ
      have res := large_drift o.p.Q J _ _ ht hJ hq ha
      simpa [F,activeQ,alive,hl] using res
  · simp [cycle,hl,expect,alive]

theorem cycle_alive (L H : Nat) (o : Outcome) :
    expect (cycle L H o) alive≤alive o := by
  by_cases h : o.tag=.live
  · simpa [alive,h] using expect_alive_le (cycle L H o)
  · simp [cycle,h,expect]

theorem cycle_loss (L M H : Nat) (o : Outcome) (ho : good o)
    (hL : 0<L) (hLM : L≤M) (hM : 0<M) (hH : M^2≤H) :
    expect (cycle L H o) loss≤loss o+11*(L:ℚ)/M := by
  by_cases hl : o.tag=.live
  · have hd := (ho.2.1 hl).1
    rw [cycle,if_pos hl]
    have hz : loss o=0 := by simp [loss,hl]
    rw [hz,zero_add]
    by_cases hQ : o.p.Q≤threshold
    · rw [if_pos hQ]; exact trial_loss L M H o.p hd hLM hM hH
    · rw [if_neg hQ]
      have h := positive_loss M H o.p hd hM hH
      apply h.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hh : (1:ℚ)≤L := by exact_mod_cast (show 1≤L by omega)
      linarith
  · simp only [cycle,if_neg hl,expect]
    have h : 0≤11*(L:ℚ)/M := by positivity
    linarith

def cohort (L H : Nat) (p : Payload) : Nat→R370PrefixTree.Tree Outcome
  | 0 => finishTree H p
  | k+1 => bind (cohort L H p k) (cycle L H)

theorem cohort_good (L H : Nat) (p : Payload) (hp : Valid p) (k : Nat) :
    All good (cohort L H p k) := by
  induction k with
  | zero => exact finish_good _ _ hp
  | succ k ih => exact all_bind good good _ _ ih (cycle_good L H)

theorem cohort_realizes (L H : Nat) (p : Payload) (k : Nat) :
    Realizes (fun o=>o.p.q) (cohort L H p k) p.q := by
  induction k with
  | zero => exact finish_realizes _ _
  | succ k ih => exact realizes_bind _ _ _ _ _ ih (cycle_realizes L H)

theorem cohort_height (L H : Nat) (p : Payload) (k : Nat) :
    height (cohort L H p k)≤H+k*(L+H+1) := by
  induction k with
  | zero => simpa [cohort] using finish_height H p
  | succ k ih =>
    have hh := R370PrefixTree.height_bind (cohort L H p k) (cycle L H) (L+H+1) (cycle_height L H)
    unfold cohort
    exact hh.trans (by rw [Nat.succ_mul]; omega)

def Fseq (L H : Nat) (p : Payload) (J : ℚ) (k : Nat) :=
  expect (cohort L H p k) (F J)
def Aseq (L H : Nat) (p : Payload) (k : Nat) :=
  expect (cohort L H p k) alive
def Lossseq (L H : Nat) (p : Payload) (k : Nat) :=
  expect (cohort L H p k) loss

theorem seq_F_nonneg (L H : Nat) (p : Payload) (hp : Valid p) (J : ℚ) (hJ : 0≤J) (k : Nat) :
    0≤Fseq L H p J k := by
  have hh := all_expect_le good (cohort L H p k) (fun _=>0) (F J)
    (cohort_good L H p hp k) (fun x hx=>F_nonneg J x hJ hx)
  simpa [expect_const,Fseq] using hh

theorem seq_alive (L H : Nat) (p : Payload) (k : Nat) :
    Aseq L H p (k+1)≤Aseq L H p k := by
  unfold Aseq
  rw [cohort,expect_bind]
  exact expect_mono _ _ _ (cycle_alive L H)

theorem seq_drift (L H : Nat) (p : Payload) (hp : Valid p) (J : ℚ)
    (hL : maxL≤L) (hJ : 0≤J) (hprice : (L:ℚ)+31921≤J*prob L) (k : Nat) :
    Fseq L H p J (k+1)+Aseq L H p k≤Fseq L H p J k := by
  unfold Fseq Aseq
  rw [cohort,expect_bind,←expect_add]
  exact all_expect_le good _ _ _ (cohort_good _ _ _ hp k)
    (fun x hx=>cycle_drift L H J x hx hL hJ hprice)

theorem seq_loss (L M H : Nat) (p : Payload) (hp : Valid p)
    (hL : 0<L) (hLM : L≤M) (hM : 0<M) (hH : M^2≤H) (k : Nat) :
    Lossseq L H p (k+1)≤Lossseq L H p k+11*(L:ℚ)/M := by
  unfold Lossseq
  rw [cohort,expect_bind]
  have h := all_expect_le good (cohort L H p k) (fun x=>expect (cycle L H x) loss)
    (fun x=>loss x+11*(L:ℚ)/M) (cohort_good _ _ _ hp k)
      (fun x hx=>cycle_loss L M H x hx hL hLM hM hH)
  rwa [expect_add,expect_const] at h

def initial : Payload := ⟨⟨4,1660⟩,5⟩

theorem initial_valid : Valid initial := by
  refine ⟨?_,by norm_num [initial],?_⟩
  · simp [R370Multi.Canon,initial]
  · change (R370RationalMajorant.r^4)^2 * (|(1660:ℚ)|/(3:ℚ)^4)≤25
    norm_num [R370RationalMajorant.r]

theorem initial_F (L H : Nat) (J : ℚ) (hJ : 0≤J) :
    Fseq L H initial J 0≤31925+J := by
  unfold Fseq cohort
  rw [expect_F]
  have hq := finish_Q H initial initial_valid
  have ha := expect_alive_le (finishTree H initial)
  have h := mul_le_mul_of_nonneg_left ha hJ
  rw [show initial.Q=(5:ℚ) by rfl] at hq
  linarith

theorem initial_loss (L M H : Nat) (hM : 4≤M) (hH : M^2≤H) :
    Lossseq L H initial 0≤44/(M:ℚ) := by
  unfold Lossseq cohort
  rw [finish_loss]
  have h := R370PrefixMass.exc_timeout_bound M H initial (by exact hM) (by omega) hH
  norm_num [initial] at h
  exact h

theorem cohort_defect (L M H k : Nat) (J : ℚ)
    (hL : maxL≤L) (hLM : L≤M) (hM : 4≤M) (hH : M^2≤H) (hk : 0<k)
    (hJ : 0≤J) (hprice : (L:ℚ)+31921≤J*prob L) :
    Aseq L H initial k+Lossseq L H initial k≤
      (31925+J)/(k:ℚ)+(44+11*(k:ℚ)*L)/M := by
  have hl : 0<L := by unfold maxL at hL; omega
  exact defect_bound (Fseq L H initial J) (Aseq L H initial) (Lossseq L H initial) J L M
    (seq_F_nonneg L H initial initial_valid J hJ) (seq_alive L H initial)
    (seq_drift L H initial initial_valid J hL hJ hprice)
    (seq_loss L M H initial initial_valid hl hLM (by omega) hH)
    (initial_F L H J hJ) (initial_loss L M H hM hH) k hk

open R370PrefixTree (eval expect_words)
open R370FiniteWalk (Word)
open R370OccupationBridge (totalRat rat_branches)
open R370MeetingRoute (run run_append hit_absorbed)

theorem all_eval (t : R370PrefixTree.Tree α) (P : α→Prop) (d : α) (w : Word)
    (ht : All P t) (hl : height t≤w.length) : P (eval d t w).1 := by
  induction t generalizing w with
  | leaf x => cases w <;> exact ht
  | fork a b ha hb =>
    cases w with
    | nil => simp [height] at hl
    | cons e w =>
      have hh : max (height a) (height b)≤w.length := by simp [height] at hl; omega
      cases e
      · simp only [eval,Bool.false_eq_true,if_false]
        exact ha _ ht.1 ((Nat.le_max_left _ _).trans hh)
      · simp only [eval,if_true]
        exact hb _ ht.2 ((Nat.le_max_right _ _).trans hh)

theorem total_rat_le (n : Nat) (f g : Word→ℚ)
    (h : ∀w,w.length=n→f w≤g w) :
    totalRat n f≤totalRat n g := by
  induction n generalizing f g with
  | zero => simpa [totalRat,R370FiniteWalk.words] using h [] rfl
  | succ n ih =>
    rw [rat_branches,rat_branches n g]
    exact add_le_add (ih _ _ (fun w hw=>h (false::w) (by simp [hw])))
                     (ih _ _ (fun w hw=>h (true::w) (by simp [hw])))

def failWord (w : Word) : ℚ := if run initial.q w=⟨0,0⟩ then 0 else 1

theorem word_failure_le (L H k : Nat) (w : Word)
    (hl : H+k*(L+H+1)≤w.length) :
    failWord w≤
      alive (eval (classify initial) (cohort L H initial k) w).1+
      loss (eval (classify initial) (cohort L H initial k) w).1 := by
  let t := cohort L H initial k
  let o := (eval (classify initial) t w).1
  have hh : height t≤w.length := (cohort_height L H initial k).trans hl
  have hg : good o := all_eval t good _ _ (cohort_good L H initial initial_valid k) hh
  by_cases hit : o.tag=.hit
  · have hs : o.p.q=⟨0,0⟩ := hg.2.2.1 hit
    obtain ⟨u,hu,hr⟩ := realizes_eval (fun x : Outcome=>x.p.q) t initial.q
      (classify initial) w (cohort_realizes L H initial k) hh
    have hr' : run initial.q w=⟨0,0⟩ := by
      rw [hu,run_append]
      change run initial.q u=o.p.q at hr
      rw [hr,hs,hit_absorbed]
    change failWord w≤alive o+loss o
    simp [failWord,hr',alive,loss,hit]
  · have part := mass_partition o
    have hs : success o=0 := by simp [success,hit]
    rw [hs,add_zero] at part
    change failWord w≤alive o+loss o
    rw [part]; unfold failWord; split <;> norm_num

theorem word_defect (L M H k n : Nat) (J : ℚ)
    (hL : maxL≤L) (hLM : L≤M) (hM : 4≤M) (hH : M^2≤H) (hk : 0<k)
    (hJ : 0≤J) (hprice : (L:ℚ)+31921≤J*prob L)
    (hn : H+k*(L+H+1)≤n) :
    totalRat n failWord≤(2:ℚ)^n*((31925+J)/(k:ℚ)+(44+11*(k:ℚ)*L)/M) := by
  let t := cohort L H initial k
  let d := classify initial
  have hh : height t≤n := (cohort_height L H initial k).trans hn
  have h := total_rat_le n failWord (fun w=>alive (eval d t w).1+loss (eval d t w).1)
    (fun w hw=>word_failure_le L H k w (by omega))
  rw [expect_words d t (fun o=>alive o+loss o) n hh] at h
  rw [expect_add] at h
  have hb := cohort_defect L M H k J hL hLM hM hH hk hJ hprice
  change expect t alive+expect t loss≤_ at hb
  exact h.trans (mul_le_mul_of_nonneg_left hb (by positivity))

theorem eventual_word_defect (ε : ℚ) (he : 0<ε) :
    ∃ N : Nat, ∀ n : Nat, N≤n →
      totalRat n failWord<ε*(2:ℚ)^n := by
  let L := maxL
  let J : ℚ := ((L:ℚ)+31921)/prob L
  have hp : 0<prob L := by unfold prob; positivity
  have hJ : 0≤J := by unfold J; exact div_nonneg (by positivity) hp.le
  have hprice : (L:ℚ)+31921≤J*prob L := by
    unfold J
    rw [div_mul_cancel₀ _ (ne_of_gt hp)]
  obtain ⟨k0,hk0⟩ := exists_nat_gt (2*(31925+J)/ε)
  let k := max 1 k0
  have hk : 0<k := by unfold k; omega
  have hkge : (k0:ℚ)≤k := by exact_mod_cast (Nat.le_max_right 1 k0)
  have hkbig : 2*(31925+J)<(k:ℚ)*ε :=
    (div_lt_iff₀ he).mp (hk0.trans_le hkge)
  obtain ⟨M0,hM0⟩ := exists_nat_gt (2*(44+11*(k:ℚ)*L)/ε)
  let M := max (max L 4) M0
  have hM : 4≤M := by unfold M; omega
  have hLM : L≤M := by unfold M; omega
  have hMge : (M0:ℚ)≤M := by exact_mod_cast (Nat.le_max_right (max L 4) M0)
  have hMbig : 2*(44+11*(k:ℚ)*L)<(M:ℚ)*ε :=
    (div_lt_iff₀ he).mp (hM0.trans_le hMge)
  let H := M^2
  refine ⟨H+k*(L+H+1),?_⟩
  intro n hn
  have hb := word_defect L M H k n J (Nat.le_refl _) hLM hM (Nat.le_refl _) hk hJ hprice hn
  have hkpos : (0:ℚ)<k := by exact_mod_cast hk
  have hMpos : (0:ℚ)<M := by exact_mod_cast (show 0<M by omega)
  have h1 : (31925+J)/(k:ℚ)<ε/2 := by
    apply (div_lt_iff₀ hkpos).mpr
    linarith
  have h2 : (44+11*(k:ℚ)*L)/(M:ℚ)<ε/2 := by
    apply (div_lt_iff₀ hMpos).mpr
    linarith
  have hh : (31925+J)/(k:ℚ)+(44+11*(k:ℚ)*L)/M<ε := by linarith
  exact hb.trans_lt (by rw [mul_comm ε]; exact mul_lt_mul_of_pos_left hh (by positivity))

end R370CycleIteration
