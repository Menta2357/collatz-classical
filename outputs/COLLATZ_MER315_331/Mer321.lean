import Mer320
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval

namespace Mer321
open Mer319
set_option maxHeartbeats 800000

def Submean (h : State → ℝ) : Prop :=
  ∀ s, h s ≤ (h (step s 0) + h (step s 1))/2

theorem levelBound (s : State) : (s.1:ℝ) ≤ potential s := by
  have p := pow_le_one₀ (show 0 ≤ Mer318.mu by norm_num [Mer318.mu])
    (show Mer318.mu ≤ 1 by norm_num [Mer318.mu]) (n:=s.1)
  have w : 0 ≤ Mer316.W s.1 s.2 := by unfold Mer316.W Mer316.lam; positivity
  unfold potential Mer318.V Mer318.base
  linarith only [p,w,Mer318.corrNonneg s.1 s.2]

theorem intervalMax (h : State → ℝ) (B : Int) (pos : 0≤B) :
    ∃ c : Int, ∀ d : Int, |d|≤B → h (0,d) ≤ h (0,c) := by
  have ne : (Finset.Icc (-B) B).Nonempty :=
    ⟨0,Finset.mem_Icc.mpr ⟨by omega,pos⟩⟩
  obtain ⟨c,_,best⟩ := Finset.exists_max_image _ (fun d => h (0,d)) ne
  exact ⟨c,fun d hd => best d (Finset.mem_Icc.mpr (abs_le.mp hd))⟩

theorem boxMax (h : State → ℝ) :
    ∃ a : State, ∀ s : State, ¬Mer318.Outside s.1 s.2 → h s ≤ h a := by
  obtain ⟨c,best⟩ := intervalMax h (132121269^2) (by positivity)
  refine ⟨(0,c),?_⟩
  rintro ⟨L,C⟩ off
  obtain ⟨z,b⟩ := Mer318.exceptionalBox L C off
  subst L
  exact best C b.le

-- A bounded function cannot keep improving by a fixed positive amount.
theorem ceiling (g : State → ℝ) (M δ : ℝ) (pos : 0<δ)
    (bound : ∀ s, g s ≤ 1)
    (grow : ∀ s, M<g s → ∃ t, g s + δ ≤ g t) (s : State) : g s ≤ M := by
  by_contra! h
  have chain (n : Nat) : ∃ t, g s + (n:ℝ)*δ ≤ g t := by
    induction n with
    | zero => exact ⟨s,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ := grow x (by linarith [show 0≤(n:ℝ)*δ by positivity])
      exact ⟨y,by rw [Nat.cast_succ]; linarith⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-g s)/δ)
  obtain ⟨t,ht⟩ := chain n
  linarith [(div_lt_iff₀ pos).mp hn,bound t]

theorem globalBound (h : State → ℝ) (hi : ∀ s, h s ≤ 1) (sub : Submean h)
    (M : ℝ) (nonneg : 0≤M)
    (box : ∀ s : State, ¬Mer318.Outside s.1 s.2 → h s ≤ M)
    (x : State) : h x ≤ M := by
  by_contra! bad
  have vpos (s : State) : 0 ≤ potential s :=
    le_trans (Nat.cast_nonneg _) (levelBound s)
  let ε := (h x-M)/(potential x+1)
  have ep : 0<ε := div_pos (by linarith) (by linarith [vpos x])
  have eq : ε*(potential x+1)=h x-M := div_mul_cancel₀ _ (by linarith [vpos x])
  let g := fun s => h s-ε*potential s
  have le (s : State) : g s ≤ h s := sub_le_self _ (mul_nonneg ep.le (vpos s))
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  have grow (s : State) (gt : M<g s) :
      ∃ t, g s + ε*Mer316.lam^N ≤ g t := by
    have out : Mer318.Outside s.1 s.2 := by
      by_contra off
      exact gt.not_ge ((le s).trans (box s off))
    have cap : s.1 ≤ N := by
      have u := mul_le_mul_of_nonneg_left (levelBound s) ep.le
      have z := (div_lt_iff₀ ep).mp hN
      unfold g at gt
      have r : (s.1:ℝ)<N := by
        apply lt_of_mul_lt_mul_left _ ep.le
        linarith [hi s]
      exact_mod_cast r.le
    have l := pow_le_pow_of_le_one Mer318.lamPos.le Mer318.lamSmall
      (show s.1-1 ≤ N by omega)
    have d := mul_le_mul_of_nonneg_left (Mer319.drift s out) ep.le
    have a : g s + ε*Mer316.lam^N ≤ (g (step s 0)+g (step s 1))/2 := by
      unfold g
      linarith only [sub s,d,mul_le_mul_of_nonneg_left l ep.le]
    rcases le_total (g (step s 0)) (g (step s 1)) with e|e
    · exact ⟨step s 1,by linarith⟩
    · exact ⟨step s 0,by linarith⟩
  have b := ceiling g M _ (mul_pos ep (pow_pos Mer318.lamPos N))
    (fun s => (le s).trans (hi s)) grow x
  unfold g at b
  linarith only [eq,b,ep]

theorem maximum (h : State → ℝ) (lo : ∀ s, 0 ≤ h s) (hi : ∀ s, h s ≤ 1)
    (sub : Submean h) : ∃ a : State, ∀ s, h s ≤ h a := by
  obtain ⟨a,box⟩ := boxMax h
  exact ⟨a,globalBound h hi sub (h a) (lo a) box⟩

theorem belowBack (h : State → ℝ) (sub : Submean h) (M : ℝ)
    (bound : ∀ s, h s ≤ M) : Mer320.Back (fun s => h s < M) := by
  intro s v hv
  have f : v=0 ∨ v=1 := by omega
  rcases f with rfl|rfl
  · linarith only [hv,sub s,bound (step s 1)]
  · linarith only [hv,sub s,bound (step s 0)]

theorem maximumPrinciple (h : State → ℝ) (lo : ∀ s, 0 ≤ h s)
    (hi : ∀ s, h s ≤ 1) (zero : h (0,0)=0)
    (sub : ∀ s, h s ≤ (h (step s 0)+h (step s 1))/2) :
    ∀ s, h s = 0 := by
  obtain ⟨a,bound⟩ := maximum h lo hi sub
  have nonpos : h a ≤ 0 := by
    by_contra! pos
    have start : h (0,0) < h a := zero.symm ▸ pos
    have bad : h a < h a :=
      Mer320.allStates (belowBack h sub (h a) bound) start a.1 a.2
    exact (lt_irrefl _ bad)
  exact fun s => le_antisymm ((bound s).trans nonpos) (lo s)

end Mer321
