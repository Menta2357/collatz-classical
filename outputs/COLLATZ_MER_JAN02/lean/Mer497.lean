import Mer496
import Mer488

namespace Mer497
open TerrasClock Mer480 Mer481

def stage (M t : Nat) (P : Nat → Bool) (x : Nat) :=
  Mer494.bad M t x || P (orbit x t)

theorem firstFail {M t h k : Nat} (P : Nat → Bool)
    (hm : 64≤M) (lo : t≤h) (hi : h≤k+5) :
    (band (stage M t P) h).length ≤ (band (Mer494.bad M t) h).length +
      countHit h t ((Mer485.J k (Mer495.next M t)).flatMap (band P)) := by
  apply Mer484.union
  intro x hx fail
  have limits := List.mem_range'_1.mp hx
  rcases Bool.or_eq_true_iff.mp fail with now|later
  · exact Or.inl now
  cases b : Mer494.bad M t x with
  | true => exact Or.inl rfl
  | false =>
    have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) limits.1
    have level : x.log2=h := by
      have l := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr limits.1
      have u := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr
        (show x<2^(h+1) by rw [Nat.pow_succ]; omega)
      omega
    obtain ⟨p,l,u,_⟩ := Mer496.physical hm pos (by omega) b
    exact Or.inr (decide_eq_true ((Mer481.member _ P _).mpr
      ⟨later,p,(Mer485.mem ..).mpr ⟨l,by omega⟩⟩))

theorem step {M t h k r : Nat} (P : Nat → Bool)
    (hm : 64≤M) (lo : t≤h) (hi : h≤k+5) (budget : M^2*r≤t)
    (size : ∀ j, Mer495.next M t≤j → j≤k+5 →
      2^(2*r)*(band P j).length ≤ 3*(k+7)^2*2^j) :
    2^r*(band (stage M t P) h).length ≤ 3*(k+7)^2*2^h := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (firstFail P hm lo hi))
  rw [Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add (Mer494.dyadic M h t r (by omega) lo budget)
    (Mer488.transport h t r (k+7) (Mer485.J k (Mer495.next M t)) P
      lo (by omega) (Mer485.size ..) (fun j hj => ((Mer485.mem ..).mp hj).elim (size j))))
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have := Nat.mul_le_mul (show 2≤k+7 by omega) (show 2≤k+7 by omega)
  rw [Nat.pow_two]
  omega

def triple (M t : Nat) (P : Nat → Bool) :=
  stage M t (stage M (Mer495.next M t) (stage M (Mer495.next M (Mer495.next M t)) P))

theorem block {M t h k r : Nat} (P : Nat → Bool)
    (hm : 64≤M) (lo : t≤h) (hi : h≤k+5)
    (budget : M^2*(4*r)≤Mer495.next M (Mer495.next M t))
    (size : ∀ j, Mer495.next M (Mer495.next M (Mer495.next M t))≤j → j≤k+5 →
      2^(8*r)*(band P j).length ≤ 3*(k+7)^2*2^j) :
    2^r*(band (triple M t P) h).length ≤ 3*(k+7)^2*2^h := by
  have a := (Mer495.lengths hm t).2
  have b := (Mer495.lengths hm (Mer495.next M t)).2
  have c := Nat.mul_le_mul_left (M^2) (show r≤4*r by omega)
  have d := Nat.mul_le_mul_left (M^2) (show 2*r≤4*r by omega)
  unfold triple
  apply step _ hm lo hi (by omega)
  intro j lj hj
  apply step _ hm lj hj (by omega)
  intro i li hi'
  rw [show 2*(2*r)=4*r by omega]
  apply step P hm li hi' budget
  rw [show 2*(4*r)=8*r by omega]
  exact size

theorem empty {M t h k r : Nat} (hm : 64≤M) (lo : t≤h) (hi : h≤k+5)
    (budget : M^2*(4*r)≤Mer495.next M (Mer495.next M t)) :
    2^r*(band (triple M t (fun _ => false)) h).length ≤ 3*(k+7)^2*2^h := by
  apply block _ hm lo hi budget
  intro j _ _
  have nil : (orig j).filter (fun _ => false) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (by simp)
  simp [band,nil]

end Mer497
