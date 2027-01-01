import Mer460

namespace Mer462
open TerrasClock Mer422 Mer451 Mer452

def land (n a D : Nat) (E : List Nat) (u : Nat) : Bool :=
  decide (orbit (a+D*u) n ∈ E)

def fiber (l : Labels) (b a D y u : Nat) : Bool :=
  decide (orbit (a+D*u) (48*b+47) = y ∧
    25*Mer450.actual (table l) (a+D*u) (48*b+47) ≤ 1536*(48*b+47))

def limit (n : Nat) := 2^((6*n+24)/25)

theorem one (l : Labels) (b a D y N : Nat) (pd : 0<D) :
    count N (fiber l b a D y) ≤ limit (48*b+47) := by
  let us := (List.range N).filter (fiber l b a D y)
  let xs := us.map (fun u => a+D*u)
  have unique : us.Nodup := List.nodup_range.filter _
  have nd : xs.Nodup := by
    unfold xs List.Nodup
    rw [List.pairwise_map]
    exact unique.imp (by
      intro u v ne eq
      exact ne (Nat.eq_of_mul_eq_mul_left pd (Nat.add_left_cancel eq)))
  have info (z : Nat) (hz : z ∈ xs) :
      orbit z (48*b+47) = y ∧
      25*Mer450.actual (table l) z (48*b+47) ≤ 1536*(48*b+47) := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  have h := lowCost l (48*b+47) y xs nd (fun z hz => (info z hz).1)
    (fun z hz => (info z hz).2)
  unfold xs at h
  rw [List.length_map] at h
  exact h

theorem union (N : Nat) (p q r : Nat → Bool)
    (sub : ∀ i, p i=true → q i=true ∨ r i=true) :
    count N p ≤ count N q + count N r := by
  simp only [asTotal]
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [Mer422.succ,Mer422.succ,Mer422.succ]
    have extra : (if p N then 1 else 0 : Nat) ≤
        (if q N then 1 else 0) + (if r N then 1 else 0) := by
      by_cases hp : p N=true
      · rcases sub N hp with h|h <;> simp [hp,h]
      · simp [hp]
    exact Nat.le_trans (Nat.add_le_add ih extra) (Nat.le_of_eq (by ac_rfl))

theorem split (l : Labels) (b a D N : Nat) (pd : 0<D) (E : List Nat) :
    count N (land (48*b+47) a D E) ≤
      count N (high (table l) b a D) + E.length*limit (48*b+47) := by
  let hit := fun (ys : List Nat) (u : Nat) =>
    land (48*b+47) a D ys u && !(high (table l) b a D u)
  have low (ys : List Nat) : count N (hit ys) ≤ ys.length*limit (48*b+47) := by
    induction ys with
    | nil => simp [count,hit,land]
    | cons y ys ih =>
      have sub (u : Nat) (hu : hit (y::ys) u = true) :
          hit ys u = true ∨ fiber l b a D y u = true := by
        simp [hit,land,high,fiber] at hu ⊢
        rcases hu with ⟨eq|mem,h⟩
        · exact Or.inr ⟨eq,h⟩
        · exact Or.inl ⟨mem,h⟩
      rw [List.length_cons,Nat.succ_mul]
      exact Nat.le_trans (union N _ _ _ sub) (Nat.add_le_add ih (one l b a D y N pd))
  apply Nat.le_trans _ (Nat.add_le_add_left (low E) (count N (high (table l) b a D)))
  apply union
  intro u hu
  by_cases h : high (table l) b a D u = true
  · exact Or.inl h
  · exact Or.inr (by simp [hit,hu,h])

theorem bound (b a D : Nat) (hb : 6698≤b) (od : D%2=1) (E : List Nat) :
    276520501248^b*count (2^(48*b+47)) (land (48*b+47) a D E) ≤
      48*276520161280^b*2^(48*b+47) + 276520501248^b*(E.length*limit (48*b+47)) := by
  obtain ⟨l,_,cert⟩ := Mer460.originals
  apply Nat.le_trans (Nat.mul_le_mul_left _ (split l b a D _ (by omega) E))
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (cert b a D hb od) _

theorem octave (b : Nat) (hb : 6698≤b) (E : List Nat) :
    let n := 48*b+47
    276520501248^b*count (2^n) (fun u => decide (orbit (2^n+u) n ∈ E)) ≤
      48*276520161280^b*2^n + 276520501248^b*(E.length*limit n) := by
  intro n
  have eq : (fun u => decide (orbit (2^n+u) n ∈ E)) = land n (2^n) 1 E := by
    funext u
    unfold land
    rw [Nat.one_mul]
  rw [eq]
  exact bound b (2^n) 1 hb (by decide) E

end Mer462
