import R370CycleIteration

namespace R370GeneralState
open R370PhysicalPrefix
open R370CycleLabels
open R370CycleIteration (maxL prob cohort cohort_good cohort_realizes cohort_height Fseq Aseq Lossseq
  seq_F_nonneg seq_alive seq_drift seq_loss expect_F expect_alive_le all_eval total_rat_le)
open R370PrefixTree (expect eval expect_words height expect_add)
open R370RenewalScalar (live_bound timeout_bound)
open R370OccupationBridge (totalRat)
open R370MeetingRoute (run run_append hit_absorbed)
open R370PrefixMass (exc_timeout_bound)
open R370PotentialDrift
open R370Multi (State Canon)
open R370FiniteWalk (Word)

theorem start_F (L H : Nat) (p : Payload) (hp : Valid p) (J : ℚ) (hJ : 0≤J) :
    Fseq L H p J 0≤p.Q+31920+J := by
  unfold Fseq cohort
  rw [expect_F]
  have hq := finish_Q H p hp
  have ha := expect_alive_le (finishTree H p)
  have h := mul_le_mul_of_nonneg_left ha hJ
  linarith

theorem start_loss (L M H : Nat) (p : Payload) (hM : p.q.d≤M) (posM : 0<M) (hH : M^2≤H) :
    Lossseq L H p 0≤11*(p.q.d:ℚ)/M := by
  unfold Lossseq cohort
  rw [finish_loss]
  exact exc_timeout_bound M H p hM posM hH

theorem general_cohort_defect (L M H k : Nat) (p : Payload) (hp : Valid p) (J : ℚ)
    (hL : maxL≤L) (hLM : L≤M) (hM : p.q.d≤M) (posM : 0<M) (hH : M^2≤H) (hk : 0<k)
    (hJ : 0≤J) (hprice : (L:ℚ)+31921≤J*prob L) :
    Aseq L H p k+Lossseq L H p k≤
      (p.Q+31920+J)/(k:ℚ)+(11*(p.q.d:ℚ)+11*(k:ℚ)*L)/M := by
  have hl : 0<L := by unfold maxL at hL; omega
  have ha := live_bound (Fseq L H p J) (Aseq L H p)
    (seq_F_nonneg L H p hp J hJ) (seq_alive L H p)
    (seq_drift L H p hp J hL hJ hprice) k hk
  have hq := div_le_div_of_nonneg_right (start_F L H p hp J hJ) (show (0:ℚ)≤k by positivity)
  have ht := timeout_bound (Lossseq L H p) (11*(L:ℚ)/M)
    (seq_loss L M H p hp hl hLM posM hH) k
  have h0 := start_loss L M H p hM posM hH
  have hh : 11*(p.q.d:ℚ)/M+(k:ℚ)*(11*(L:ℚ)/M) =
      (11*(p.q.d:ℚ)+11*(k:ℚ)*L)/M := by ring
  linarith

def stateFail (s : State) (w : Word) : ℚ := if run s w=⟨0,0⟩ then 0 else 1

theorem general_word_le (L H k : Nat) (p : Payload) (hp : Valid p) (w : Word)
    (hl : H+k*(L+H+1)≤w.length) :
    stateFail p.q w≤
      alive (eval (classify p) (cohort L H p k) w).1+
      loss (eval (classify p) (cohort L H p k) w).1 := by
  let t := cohort L H p k
  let o := (eval (classify p) t w).1
  have hh : height t≤w.length := (cohort_height L H p k).trans hl
  have hg : good o := all_eval t good _ _ (cohort_good L H p hp k) hh
  by_cases hit : o.tag=.hit
  · have hs : o.p.q=⟨0,0⟩ := hg.2.2.1 hit
    obtain ⟨u,hu,hr⟩ := realizes_eval (fun x : Outcome=>x.p.q) t p.q
      (classify p) w (cohort_realizes L H p k) hh
    have hr' : run p.q w=⟨0,0⟩ := by
      rw [hu,run_append]
      change run p.q u=o.p.q at hr
      rw [hr,hs,hit_absorbed]
    change stateFail p.q w≤alive o+loss o
    simp [stateFail,hr',alive,loss,hit]
  · have part := mass_partition o
    have hs : success o=0 := by simp [success,hit]
    rw [hs,add_zero] at part
    change stateFail p.q w≤alive o+loss o
    rw [part]; unfold stateFail; split <;> norm_num

theorem general_word_defect (L M H k n : Nat) (p : Payload) (hp : Valid p) (J : ℚ)
    (hL : maxL≤L) (hLM : L≤M) (hM : p.q.d≤M) (posM : 0<M) (hH : M^2≤H) (hk : 0<k)
    (hJ : 0≤J) (hprice : (L:ℚ)+31921≤J*prob L)
    (hn : H+k*(L+H+1)≤n) :
    totalRat n (stateFail p.q)≤(2:ℚ)^n*
      ((p.Q+31920+J)/(k:ℚ)+(11*(p.q.d:ℚ)+11*(k:ℚ)*L)/M) := by
  let t := cohort L H p k
  let d := classify p
  have hh : height t≤n := (cohort_height L H p k).trans hn
  have h := total_rat_le n (stateFail p.q) (fun w=>alive (eval d t w).1+loss (eval d t w).1)
    (fun w hw=>general_word_le L H k p hp w (by omega))
  rw [expect_words d t (fun o=>alive o+loss o) n hh] at h
  rw [expect_add] at h
  have hb := general_cohort_defect L M H k p hp J hL hLM hM posM hH hk hJ hprice
  change expect t alive+expect t loss≤_ at hb
  exact h.trans (mul_le_mul_of_nonneg_left hb (by positivity))

theorem eventual_payload_defect (p : Payload) (hvalid : Valid p) (ε : ℚ) (he : 0<ε) :
    ∃ N : Nat, ∀ n : Nat, N≤n →
      totalRat n (stateFail p.q)<ε*(2:ℚ)^n := by
  let L := maxL
  let J : ℚ := ((L:ℚ)+31921)/prob L
  have hp : 0<prob L := by unfold prob; positivity
  have hJ : 0≤J := by unfold J; exact div_nonneg (by positivity) hp.le
  have hprice : (L:ℚ)+31921≤J*prob L := by
    unfold J; rw [div_mul_cancel₀ _ (ne_of_gt hp)]
  obtain ⟨k0,hk0⟩ := exists_nat_gt (2*(p.Q+31920+J)/ε)
  let k := max 1 k0
  have hk : 0<k := by unfold k; omega
  have hkge : (k0:ℚ)≤k := by exact_mod_cast (Nat.le_max_right 1 k0)
  have hkbig : 2*(p.Q+31920+J)<(k:ℚ)*ε :=
    (div_lt_iff₀ he).mp (hk0.trans_le hkge)
  obtain ⟨M0,hM0⟩ := exists_nat_gt (2*(11*(p.q.d:ℚ)+11*(k:ℚ)*L)/ε)
  let M := max (max L (max p.q.d 1)) M0
  have hM : p.q.d≤M := by unfold M; omega
  have posM : 0<M := by unfold M; omega
  have hLM : L≤M := by unfold M; omega
  have hMge : (M0:ℚ)≤M := by exact_mod_cast (Nat.le_max_right (max L (max p.q.d 1)) M0)
  have hMbig : 2*(11*(p.q.d:ℚ)+11*(k:ℚ)*L)<(M:ℚ)*ε :=
    (div_lt_iff₀ he).mp (hM0.trans_le hMge)
  let H := M^2
  refine ⟨H+k*(L+H+1),?_⟩
  intro n hn
  have hb := general_word_defect L M H k n p hvalid J (Nat.le_refl _) hLM hM posM (Nat.le_refl _) hk hJ hprice hn
  have hkpos : (0:ℚ)<k := by exact_mod_cast hk
  have hMpos : (0:ℚ)<M := by exact_mod_cast posM
  have h1 : (p.Q+31920+J)/(k:ℚ)<ε/2 := by
    apply (div_lt_iff₀ hkpos).mpr; linarith
  have h2 : (11*(p.q.d:ℚ)+11*(k:ℚ)*L)/(M:ℚ)<ε/2 := by
    apply (div_lt_iff₀ hMpos).mpr; linarith
  have hh : (p.Q+31920+J)/(k:ℚ)+(11*(p.q.d:ℚ)+11*(k:ℚ)*L)/M<ε := by linarith
  exact hb.trans_lt (by rw [mul_comm ε]; exact mul_lt_mul_of_pos_left hh (by positivity))

theorem eventual_state_defect (s : State) (hs : Canon s) (ε : ℚ) (he : 0<ε) :
    ∃ N : Nat, ∀ n : Nat,N≤n→totalRat n (stateFail s)<ε*(2:ℚ)^n := by
  let Q := potentialSq s+1
  let p : Payload := ⟨s,Q⟩
  have hx := potential_nonneg s
  have hp : Valid p := by
    refine ⟨hs,?_,?_⟩
    · change 0≤potentialSq s+1; linarith
    · change potentialSq s≤(potentialSq s+1)^2
      nlinarith only [hx,sq_nonneg (potentialSq s)]
  exact eventual_payload_defect p hp ε he

end R370GeneralState
