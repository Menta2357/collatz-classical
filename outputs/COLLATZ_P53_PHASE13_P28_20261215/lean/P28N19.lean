import P28N19Books

namespace P28N19
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)
open PhaseSeven (Off)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Only use a source outside both original obligations as well as the five sectors. -/
def Allowed (i : Nat) := U i ∧ Off i ∧ i%2048≠941 ∧ i%2048≠283
def Cut : Prop := ∀ i, Allowed i → Transfer i
def IH (origin : Nat) : Prop :=
  ∀ i, Allowed i → 4096 * RankSeven.rank i < 729 * RankSeven.rank origin → Transfer i

theorem oldSourceFails (k : Nat) (hk : 0 < k) :
    (3^42*2^62*k - 388735)%3 = 2 := by
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem phases (t : Nat) :
    j t % 2048 = 941 ∧ v t % 2048 = 49 ∧ v t % 54 = 19 := by
  unfold j v
  omega

theorem safe (t : Nat) : P53Three.Safe (v t) :=
  P53Three.affineSafe 369768517786189873 369768517790072832 t
    (by unfold P53Three.AffineSafe; decide)

theorem eligible {i : Nat} (phase : i%2048=49) (hs : P53Three.Safe i) : U i := by
  apply P53Three.uOfSafe hs
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

theorem admitted (t : Nat) : Allowed (v t) := by
  have hp := (phases t).2.1
  refine ⟨eligible hp (safe t), ?_, by omega, by omega⟩
  unfold Off
  omega

def row : Four.Row := ⟨9223372036757920685,9223372036854775808,
  369768517786189873,369768517790072832⟩

theorem valid : AutoRank.check RankSeven.weights row = true := by decide +kernel

theorem down (t : Nat) :
    4096*RankSeven.rank (v t) < 729*RankSeven.rank (j t) :=
  AutoRank.sound RankSeven.weights row valid t

theorem numerical (t : Nat) :
    4096*(2*v t+1) < 729*(2*j t+1) ∧ v t < j t := by
  unfold j v
  omega

theorem actualX (t : Nat) : Converges (X (j t)) ↔ Converges (X (v t)) :=
  P53Three.meeting (leftJ t) (leftV t)
theorem actualY (t : Nat) : Converges (Y (j t)) ↔ Converges (Y (v t)) :=
  P53Three.meeting (rightJ t) (rightV t)

/-- Orientation is preserved. Only physical meetings are used backwards. -/
theorem transport (t : Nat) : Transfer (j t) ↔ Transfer (v t) := by
  unfold Transfer
  exact imp_congr (actualX t) (actualY t)

theorem fromIH (t : Nat) (ih : IH (j t)) : Transfer (j t) :=
  (transport t).mpr (ih _ (admitted t) (down t))

theorem fromCut (ext : Cut) (t : Nat) : Transfer (j t) :=
  fromIH t (fun i hi _ => ext i hi)

theorem restrict (src : PhaseSeven.Sources) : Cut :=
  fun i h => PhaseSeven.restrict src i h.1 h.2.1

theorem stepAt (t : Nat) (pay : Transfer (v t)) :
    Converges (3*a t-1) → Converges (9*a t-1) := by
  intro h
  exact (P53Three.pathConv (out20 t)).mpr
    ((transport t).mpr pay ((P53Three.pathConv (in19 t)).mp h))

theorem normalize (t : Nat) :
    Converges (9*a t-1) ↔ Converges (27*a t-1) :=
  P53Three.meeting (out20 t) (out21 t)

theorem general (ext : Cut) (A : Nat) (h : 2^65 ∣ A+3^18) :
    Converges (3*A-1) → Converges (9*A-1) := by
  obtain ⟨s,hs⟩ := h
  cases s with
  | zero => simp at hs
  | succ t =>
    have eq : A = a t := by
      unfold a
      simp only [Nat.reducePow] at hs
      omega
    rw [eq]
    exact stepAt t (ext _ (admitted t))

theorem step65 (ext : Cut) (d : Nat) (h : 2^65 ∣ d+1) :
    Converges (3^19*d-1) → Converges (3^20*d-1) := by
  have g : 2^65 ∣ 3^18*d+3^18 := by
    obtain ⟨s,hs⟩ := h
    refine ⟨3^18*s, ?_⟩
    simp only [Nat.reducePow] at hs ⊢
    omega
  have move := general ext (3^18*d) g
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at move
  exact move

def d (k : Nat) := 2^110*k-1
def param (k : Nat) := 3^18*2^45*k-1

theorem original (k : Nat) (hk : 0 < k) :
    j (param k) = 3^18*2^108*k-96855123 ∧
    v (param k) = 3^34*2^78*k-3882959 ∧
    a (param k) = 3^18*d k := by
  unfold j v a param d
  simp only [Nat.reducePow,Nat.reduceMul]
  omega

theorem step (src : PhaseSeven.Sources) (k : Nat) (hk : 0 < k) :
    Converges (3^19*d k-1) → Converges (3^20*d k-1) := by
  apply step65 (restrict src)
  refine ⟨2^45*k, ?_⟩
  unfold d
  simp only [Nat.reducePow]
  omega

end P28N19
