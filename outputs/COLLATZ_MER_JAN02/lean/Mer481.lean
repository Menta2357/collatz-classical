import Mer480
namespace Mer481
open Mer480

def Good (D B j : Nat) (L : List Nat) :=
  L.Nodup ∧ (∀ w ∈ L, 2^j≤w ∧ w<2^(j+1)) ∧ D*L.length≤B*2^j

theorem localEnergy (h t R : Nat) (F : List Nat) (nd : F.Nodup)
    (lo : ∀ w ∈ F, R≤w) :
    (R+1)*(countHit h t F)^2 ≤ F.length*Gplus h t F := by
  have lower (L : List Nat) (ok : ∀ w ∈ L, R≤w) :
      (R+1)*((L.map (f h t)).map (fun x => x^2)).sum ≤ Gplus h t L := by
    induction L with
    | nil => simp [Gplus]
    | cons w L ih =>
      unfold Gplus
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (ok w (by simp))))
        (ih (fun y hy => ok y (by simp [hy])))
  rw [hits h t F nd]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Mer477.cauchy _))
  rw [List.length_map,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (lower F lo)

theorem one (h t D B j : Nat) (L : List Nat) (ok : Good D B j L) :
    D*(countHit h t L)^2 ≤ B*Gplus h t L := by
  have p := localEnergy h t (2^j) L ok.1 (fun w hw => (ok.2.1 w hw).1)
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^j from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm, Nat.mul_left_comm (2^j) B]
  apply Nat.le_trans (Nat.mul_le_mul_left D
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ (2^j))) p))
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ok.2.2

theorem disjoint (D B : Nat) (J : List Nat) (F : Nat → List Nat)
    (nd : J.Nodup) (ok : ∀ j ∈ J, Good D B j (F j)) :
    (J.flatMap F).Nodup := by
  induction J with
  | nil => simp
  | cons j J ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    have a := ok j (by simp)
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨a.1,ih tail (fun i hi => ok i (by simp [hi])),?_⟩
    intro w hw y hy eq
    subst y
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hy
    have b := (ok i (by simp [hi])).2.1 w mem
    have c := a.2.1 w hw
    have nz : w≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) c.1)
    have eq1 : w.log2=i := by
      have := (Nat.le_log2 nz).mpr b.1
      have lt := (Nat.log2_lt nz).mpr b.2
      omega
    have ge := (Nat.le_log2 nz).mpr c.1
    have lt := (Nat.log2_lt nz).mpr c.2
    exact no ((show i=j by omega) ▸ hi)

theorem flatten (J : List Nat) (F : Nat → List Nat) (g : Nat → Nat) :
    ((J.flatMap F).map g).sum = (J.map (fun j => ((F j).map g).sum)).sum := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [List.flatMap_cons,List.map_append,Mer477.appendSum,ih,List.map_cons,List.sum_cons]

theorem clean (h t D B : Nat) (le : t≤h) (J : List Nat) (F : Nat → List Nat)
    (nd : J.Nodup) (ok : ∀ j ∈ J, Good D B j (F j)) :
    D*(countHit h t (J.flatMap F))^2 ≤ J.length*B*(t+2)*4^h := by
  let g := fun j => countHit h t (F j)
  have dn := disjoint D B J F nd ok
  have eq : countHit h t (J.flatMap F) = (J.map g).sum := by
    rw [hits h t _ dn,flatten]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact (hits h t _ (ok j hj).1).symm
  have aux (I : List Nat) (val : ∀ j ∈ I, Good D B j (F j)) :
      D*((I.map g).map (fun x => x^2)).sum ≤ B*Gplus h t (I.flatMap F) := by
    induction I with
    | nil => simp [Gplus]
    | cons i I ih =>
      unfold Gplus
      rw [List.flatMap_cons,List.map_append,Mer477.appendSum,Nat.mul_add B]
      simp only [List.map_cons,List.sum_cons,Nat.mul_add D]
      exact Nat.add_le_add (one h t D B i _ (val i (by simp))) (ih (fun j hj => val j (by simp [hj])))
  rw [eq]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Mer477.cauchy _))
  rw [List.length_map,Nat.mul_left_comm, Nat.mul_assoc (J.length*B),Nat.mul_assoc J.length]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (aux J ok)
    (Nat.mul_le_mul_left _ (globalBound h t le _ dn)))

theorem prune (J : List Nat) :
    ∃ I : List Nat, I.Nodup ∧ I.length ≤ J.length ∧ ∀ j, j ∈ I ↔ j ∈ J := by
  induction J with
  | nil => exact ⟨[],by simp⟩
  | cons j J ih =>
    obtain ⟨I,nd,sz,mem⟩ := ih
    by_cases h : j ∈ I
    · refine ⟨I,nd,by simp; omega,?_⟩
      intro i
      rw [List.mem_cons,← mem]
      exact ⟨Or.inr,fun z => z.elim (fun e => e.symm ▸ h) id⟩
    · exact ⟨j::I,List.nodup_cons.mpr ⟨h,nd⟩,by simpa using sz,by simp [mem]⟩

theorem transport (h t D B : Nat) (le : t≤h) (J : List Nat) (F : Nat → List Nat)
    (ok : ∀ j ∈ J, Good D B j (F j)) :
    D*(countHit h t (J.flatMap F))^2 ≤ J.length*B*(t+2)*4^h := by
  obtain ⟨I,nd,sz,mem⟩ := prune J
  have eq : hit t (J.flatMap F) = hit t (I.flatMap F) := by
    funext x
    simp [hit,List.mem_flatMap,mem]
  unfold countHit
  rw [eq]
  exact Nat.le_trans (clean h t D B le I F nd (fun j hj => ok j ((mem j).mp hj)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sz)))

def band (P : Nat → Bool) (j : Nat) := (orig j).filter P

theorem filtered (h t D B : Nat) (le : t≤h) (J : List Nat) (P : Nat → Bool)
    (size : ∀ j ∈ J, D*(band P j).length ≤ B*2^j) :
    D*(countHit h t (J.flatMap (band P)))^2 ≤ J.length*B*(t+2)*4^h := by
  apply transport _ _ _ _ le
  intro j hj
  refine ⟨List.Pairwise.filter _ ((List.pairwise_lt_range' 1).imp Nat.ne_of_lt),?_,size j hj⟩
  intro w hw
  have hs := List.mem_range'_1.mp (List.mem_filter.mp hw).1
  rw [Nat.pow_succ]
  omega

theorem quadratic (h t D B : Nat) (le : t≤h) (J : List Nat) (F : Nat → List Nat)
    (ok : ∀ j ∈ J, Good D B j (F j)) :
    D*(countHit h t (J.flatMap F))^2 ≤ J.length^2*B*(t+2)*4^h := by
  have sq : J.length ≤ J.length^2 := by
    rw [Nat.pow_two]
    cases J with
    | nil => exact Nat.le_refl _
    | cons j ys => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact Nat.le_trans (transport h t D B le J F ok)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sq)))

theorem member (J : List Nat) (P : Nat → Bool) (x : Nat) :
    x ∈ J.flatMap (band P) ↔ P x=true ∧ 0<x ∧ x.log2 ∈ J := by
  simp only [List.mem_flatMap,band,List.mem_filter,orig,List.mem_range'_1]
  constructor
  · rintro ⟨j,hj,⟨lo,hi⟩,hp⟩
    have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
    have a := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr lo
    have b : x.log2<j+1 := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr (by rw [Nat.pow_succ]; omega)
    exact ⟨hp,pos,by rw [show x.log2=j by omega]; exact hj⟩
  · rintro ⟨hp,pos,hj⟩
    have hi := Nat.lt_log2_self (n:=x)
    rw [Nat.pow_succ] at hi
    exact ⟨x.log2,hj,⟨Nat.log2_self_le (Nat.ne_of_gt pos),by omega⟩,hp⟩

end Mer481
