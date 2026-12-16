import FirstLandingMass
import ShortcutHistory

/-! Physical first entries for the reviewed one-odd construction.
Every statement concerns the total shortcut map and its original source.
The counting module selects and counts admissible indices separately. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace CollatzOccupation
open CollatzLanding

/-- First entry at the physical clock `t`, retaining original `n`. -/
def FirstEntry (I : Finset ℕ) (B t n y : ℕ) : Prop :=
  n∈I ∧ Collatz.terras_iter t n=y ∧ y≤B ∧
    ∀ i : ℕ, i<t → B<Collatz.terras_iter i n

theorem firstEntry_unique {I : Finset ℕ} {B t s n y z : ℕ}
    (ht : FirstEntry I B t n y) (hs : FirstEntry I B s n z) : t=s ∧ y=z := by
  have he : t=s := by
    rcases lt_trichotomy t s with h|h|h
    · have ha := hs.2.2.2 t h
      rw [ht.2.1] at ha
      exact False.elim (Nat.not_lt_of_ge ht.2.2.1 ha)
    · exact h
    · have ha := ht.2.2.2 s h
      rw [hs.2.1] at ha
      exact False.elim (Nat.not_lt_of_ge hs.2.2.1 ha)
  exact ⟨he,by rw [←ht.2.1,←hs.2.1,he]⟩

theorem firstEntry_arrival {I : Finset ℕ} {B t n y : ℕ}
    (ht : 0<t) (he : FirstEntry I B t n y) :
    n∈landingFibre I B (t-1) y := by
  have hclock : t-1+1=t := by omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨mem_live_iff.mpr ⟨he.1,?_⟩,?_⟩,?_⟩
  · intro i hi; exact he.2.2.2 i (by omega)
  · rw [hclock,he.2.1]; exact he.2.2.1
  · rw [hclock]; exact he.2.1

private theorem even_step (y : ℕ) : Collatz.terras (2*y)=y := by
  have := Collatz.two_mul_terras_even (2*y) (by omega)
  omega

theorem halves_iter (q y : ℕ) : Collatz.terras_iter q (2^q*y)=y := by
  induction q with
  | zero => simp [Collatz.terras_iter]
  | succ q ih =>
    have he : 2^(q+1)*y=2*(2^q*y) := by rw [pow_succ]; ring
    rw [he,Collatz.terras_iter,even_step]
    exact ih

theorem halves_prefix (q i y : ℕ) (hi : i≤q) :
    Collatz.terras_iter i (2^q*y)=2^(q-i)*y := by
  have he : 2^q*y=2^i*(2^(q-i)*y) := by
    rw [←mul_assoc,←pow_add,show i+(q-i)=q by omega]
  rw [he,halves_iter]

theorem halves_oddCount (q y : ℕ) :
    CollatzShortcut.oddCount (2^q*y) q=0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have he : 2^(q+1)*y=2*(2^q*y) := by rw [pow_succ]; ring
    rw [he,show q+1=1+q by omega,CollatzShortcut.oddCount_shift]
    have hf : Collatz.terras_iter 1 (2*(2^q*y))=2^q*y := by
      simpa only [Collatz.terras_iter] using even_step (2^q*y)
    rw [hf,ih]
    simp [CollatzShortcut.oddCount,Collatz.terras_iter]

private theorem halves_first {I : Finset ℕ} {B q y : ℕ}
    (hn : 2^q*y∈I) (hy : y≤B) (hb : B<2*y) :
    FirstEntry I B q (2^q*y) y := by
  refine ⟨hn,halves_iter q y,hy,?_⟩
  intro i hi
  rw [halves_prefix q i y (by omega)]
  have hp : 2≤2^(q-i) := by
    exact Nat.pow_le_pow_right (by omega : 1≤2) (by omega : 1≤q-i)
  nlinarith

/-- Exactly the source prescribed in the reviewed paper. -/
def oneOddSource (h y j : ℕ) : ℕ :=
  2^(h+1-j)*((2^(j+1)*y-1)/3)

private theorem predecessor_facts (y j : ℕ)
    (hc : (2^(j+1)*y)%3=1) :
    3*((2^(j+1)*y-1)/3)+1=2^(j+1)*y ∧
      ((2^(j+1)*y-1)/3)%2=1 := by
  have hd := Nat.mod_add_div (2^(j+1)*y-1) 3
  have he : 2^(j+1)*y=2*(2^j*y) := by rw [pow_succ]; ring
  have hm := Nat.mod_add_div (2^(j+1)*y) 3
  constructor
  · omega
  · omega

theorem oneOddSource_affine (h y j : ℕ) (hj : j≤h+1)
    (hc : (2^(j+1)*y)%3=1) :
    3*oneOddSource h y j+2^(h+1-j)=2^(h+2)*y := by
  have hp := (predecessor_facts y j hc).1
  have he : (h+1-j)+(j+1)=h+2 := by omega
  unfold oneOddSource
  calc
    _ = 2^(h+1-j)*(3*((2^(j+1)*y-1)/3)+1) := by ring
    _ = 2^(h+1-j)*(2^(j+1)*y) := by rw [hp]
    _ = 2^(h+2)*y := by rw [←mul_assoc,←pow_add,he]

private theorem one_odd_path {I : Finset ℕ} {B k j u y : ℕ}
    (hn : 2^k*u∈I) (hu : u%2=1) (huB : B<u)
    (he : 3*u+1=2^(j+1)*y) (hy : y≤B) (hband : B<2*y) :
    FirstEntry I B (k+1+j) (2^k*u) y := by
  have hf : Collatz.terras u=2^j*y := by
    have ht := Collatz.two_mul_terras_odd u hu
    have hp : 2^(j+1)*y=2*(2^j*y) := by rw [pow_succ]; ring
    omega
  have hcheckpoint : Collatz.terras_iter (k+1) (2^k*u)=2^j*y := by
    rw [Collatz.terras_iter_succ',halves_iter,hf]
  refine ⟨hn,?_,hy,?_⟩
  · rw [←Collatz.terras_iter_add (k+1) j, hcheckpoint,halves_iter]
  · intro i hi
    by_cases hik : i≤k
    · rw [halves_prefix k i u hik]
      have hp0 : 0<2^(k-i) := by positivity
      have hp : 1≤2^(k-i) := by omega
      nlinarith
    · let q := i-(k+1)
      have hiq : i=(k+1)+q := by dsimp [q]; omega
      have hq : q<j := by omega
      rw [hiq,←Collatz.terras_iter_add (k+1) q,hcheckpoint,
        halves_prefix j q y (by omega)]
      have hp : 2≤2^(j-q) :=
        Nat.pow_le_pow_right (by omega : 1≤2) (by omega : 1≤j-q)
      nlinarith

private theorem band_four (L y : ℕ) (hL : 2≤L)
    (hy : 3*(2^L)<4*y) : 3*(2^L)+4≤4*y := by
  have he : 2^L=4*2^(L-2) := by
    rw [show L=(L-2)+2 by omega,pow_add]
    norm_num
    ring
  omega

theorem oneOddSource_first (L M y j : ℕ) (hL : 2≤L) (hM : L+4≤M)
    (hy : 3*(2^L)<4*y ∧ y≤2^L)
    (hj : 1≤j ∧ j≤M-L+1) (hc : (2^(j+1)*y)%3=1) :
    FirstEntry (dyadicCohort M) (2^L) (M-L+2)
      (oneOddSource (M-L) y j) y := by
  let h := M-L
  let k := h+1-j
  let u := (2^(j+1)*y-1)/3
  have hp := predecessor_facts y j hc
  have ha := oneOddSource_affine h y j hj.2 hc
  have hpow : 2^(h+2)=4*2^h := by rw [pow_add]; norm_num; ring
  have hX : 2^M=2^h*2^L := by rw [←pow_add]; congr 1; dsimp [h]; omega
  have hk : k≤h := by dsimp [k,h]; omega
  have hsmall : 2^k≤2^h := Nat.pow_le_pow_right (by omega) hk
  have h4 := band_four L y hL hy.1
  have hscaled := Nat.mul_le_mul_left (2^h) h4
  have huB : 2^L<u := by
    have hpow4 : 4≤2^(j+1) :=
      Nat.pow_le_pow_right (by omega : 1≤2) (by omega : 2≤j+1)
    have hmul := Nat.mul_le_mul_right y hpow4
    dsimp [u]
    nlinarith [hp.1]
  have hn : oneOddSource h y j∈dyadicCohort M := by
    apply Finset.mem_Ico.mpr
    change 2^M≤oneOddSource h y j ∧ oneOddSource h y j<2^(M+1)
    rw [pow_succ 2 M,hX]
    rw [hpow] at ha
    have hupp := Nat.mul_le_mul_left (4*2^h) hy.2
    have hpos : 0<2^h := by positivity
    have hposk : 0<2^k := by positivity
    change 2^h*2^L≤oneOddSource h y j ∧ oneOddSource h y j<(2^h*2^L)*2
    dsimp [k] at hsmall hposk
    constructor
    · nlinarith only [ha,hscaled,hsmall,hpos]
    · nlinarith only [ha,hupp,hposk,hscaled,hsmall,hpos]
  have ht : k+1+j=M-L+2 := by dsimp [k,h]; omega
  rw [←ht]
  exact one_odd_path hn hp.2 huB hp.1 hy.2 (by omega)

theorem oneOddSource_injective (L M y j z q : ℕ)
    (hL : 2≤L) (hM : L+4≤M)
    (hy : 3*(2^L)<4*y ∧ y≤2^L) (hz : 3*(2^L)<4*z ∧ z≤2^L)
    (hj : 1≤j ∧ j≤M-L+1) (hq : 1≤q ∧ q≤M-L+1)
    (hc : (2^(j+1)*y)%3=1) (hd : (2^(q+1)*z)%3=1)
    (he : oneOddSource (M-L) y j=oneOddSource (M-L) z q) : y=z ∧ j=q := by
  have hfy := oneOddSource_first L M y j hL hM hy hj hc
  have hfz := oneOddSource_first L M z q hL hM hz hq hd
  rw [←he] at hfz
  have hyz := (firstEntry_unique hfy hfz).2
  have ha := oneOddSource_affine (M-L) y j hj.2 hc
  have hb := oneOddSource_affine (M-L) z q hq.2 hd
  rw [←he,←hyz] at hb
  have hp : 2^(M-L+1-j)=2^(M-L+1-q) := by omega
  have hk := Nat.pow_right_injective (by omega : 2≤(2:ℕ)) hp
  exact ⟨hyz,by omega⟩

/-- The already reviewed early-row sources are formalized here. -/
def earlySource (L M y : ℕ) : ℕ :=
  if y=2^L then 2^M else 2^(M-L+1)*y

def earlyTime (L M y : ℕ) : ℕ :=
  if y=2^L then M-L else M-L+1

theorem earlySource_first (L M y : ℕ) (hL : 2≤L) (hM : L+4≤M)
    (hy : y∈targets (2^L)) :
    FirstEntry (dyadicCohort M) (2^L) (earlyTime L M y) (earlySource L M y) y := by
  have hband := mem_targets.mp hy
  have hX : 2^M=2^(M-L)*2^L := by rw [←pow_add]; congr 1; omega
  have hpos : 0<2^(M-L) := by positivity
  by_cases he : y=2^L
  · subst y
    simp only [earlyTime,earlySource,ite_true]
    rw [hX]
    apply halves_first
    · apply Finset.mem_Ico.mpr
      rw [←hX,pow_succ]
      have : 0<2^M := by positivity
      omega
    · rfl
    · have : 0<2^L := by positivity
      omega
  · have hn : 2^(M-L+1)*y∈dyadicCohort M := by
      apply Finset.mem_Ico.mpr
      rw [pow_succ 2 M,pow_succ 2 (M-L),hX]
      have hlo : 2^L<2*y := by omega
      have hhi : y<2^L := by omega
      have hslo := Nat.mul_le_mul_left (2^(M-L)) hlo.le
      have hshi := Nat.mul_lt_mul_of_pos_left hhi (by positivity : 0<2*2^(M-L))
      constructor <;> nlinarith
    simp only [earlyTime,earlySource,if_neg he]
    exact halves_first hn hband.2 (by omega)

/-- Individual original-source ledger at every actual first entry. -/
theorem firstEntry_history {I : Finset ℕ} {B t n y : ℕ}
    (he : FirstEntry I B t n y) :
    CollatzShortcut.g n t*(y:ℚ)=(n:ℚ)+CollatzShortcut.cost n t := by
  simpa only [he.2.1] using CollatzShortcut.weighted_identity n t

/-- A bounded suffix certificate composes with the physical entry clock. -/
theorem firstEntry_bounded_suffix {I : Finset ℕ} {B t n y R : ℕ}
    (he : FirstEntry I B t n y) (hy : ∃ r≤R,Collatz.terras_iter r y=1) :
    ∃ s≤t+R,Collatz.terras_iter s n=1 := by
  obtain ⟨r,hr,hyr⟩ := hy
  refine ⟨t+r,by omega,?_⟩
  rw [←Collatz.terras_iter_add t r,he.2.1,hyr]

/-- The prefix and landing tail keep the complete original ratio and cost. -/
theorem firstEntry_history_shift {I : Finset ℕ} {B t n y : ℕ}
    (he : FirstEntry I B t n y) (q : ℕ) :
    CollatzShortcut.g n (t+q)=CollatzShortcut.g n t*CollatzShortcut.g y q ∧
    CollatzShortcut.cost n (t+q)=CollatzShortcut.cost n t+
      CollatzShortcut.g n t*CollatzShortcut.cost y q := by
  constructor
  · simpa only [he.2.1] using CollatzShortcut.g_shift n t q
  · simpa only [he.2.1] using CollatzShortcut.cost_shift n t q

end CollatzOccupation
