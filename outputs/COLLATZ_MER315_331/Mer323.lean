import Mer322

namespace Mer323
open Mer315 Mer319
open TerrasClock (orbit shortcut)

def misses (k N : Nat) (x y : Nat → Nat) : Finset Nat :=
  (Finset.range N).filter (fun n => orbit (x n) k ≠ orbit (y n) k)

def branch (x : Nat → Nat) (b u : Nat) := shortcut (x (b+2*u))

theorem symm (k N : Nat) (x y : Nat → Nat) :
    misses k N x y = misses k N y x := by
  ext n
  simp only [misses,Finset.mem_filter,ne_comm]

theorem splitBound (k N : Nat) (x y : Nat → Nat) :
    (misses (k+1) (2*N) x y).card ≤
      (misses k N (branch x 0) (branch y 0)).card +
      (misses k N (branch x 1) (branch y 1)).card := by
  let f := fun b u : Nat => b+2*u
  let S := fun b => misses k N (branch x b) (branch y b)
  have incl : misses (k+1) (2*N) x y ⊆ (S 0).image (f 0) ∪ (S 1).image (f 1) := by
    intro n hn
    obtain ⟨lt,ne⟩ := Finset.mem_filter.mp hn
    have l := Finset.mem_range.mp lt
    rw [Nat.add_comm k 1,TerrasClock.orbit_add,TerrasClock.orbit_add] at ne
    obtain ⟨b,⟨hb,u,eq⟩,_⟩ := Mer315.split n
    have hu : u ∈ S b := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
      rw [eq] at ne
      exact ne
    have mem : n ∈ (S b).image (f b) := Finset.mem_image.mpr ⟨u,hu,eq.symm⟩
    apply Finset.mem_union.mpr
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact Or.inl mem
    · exact Or.inr mem
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

theorem affineBranch (a p b : Nat) :
    branch (val a p) b = val (next a p b) (p+bit a p b) := by
  funext u
  exact child a p b u

theorem reorient (k N H M L p b : Nat) :
    ∃ A B l r : Nat, physical H M L p b=(l,gap A B l) ∧
      misses k N (branch (val H (p+L)) b) (branch (val M p) b) =
      misses k N (val A (r+l)) (val B r) := by
  rw [affineBranch,affineBranch]
  unfold physical
  dsimp only
  rcases transition H M L p b with ⟨le,level,_⟩|⟨z,u,v,level,_⟩
  · rw [if_pos le]
    refine ⟨_,_,_,p+bit M p b,rfl,?_⟩
    rw [level]
  · have no : ¬bit M p b ≤ L+bit H (p+L) b := by omega
    rw [if_neg no]
    refine ⟨_,_,1,p+L+bit H (p+L) b,rfl,?_⟩
    rw [symm,level]

theorem countPair (k H M L p : Nat) :
    Mer322.count k (physical H M L p 0) + Mer322.count k (physical H M L p 1) =
      Mer322.count (k+1) (L,gap H M L) := by
  rw [Mer322.count_succ]
  rcases permutation H M L p with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,Nat.add_comm]

theorem physicalBound (k B H M L p : Nat) :
    (misses k (2^k*B) (val H (p+L)) (val M p)).card ≤
      B*Mer322.count k (L,gap H M L) := by
  induction k generalizing H M L p with
  | zero =>
    rw [Mer322.count_zero,pow_zero,one_mul]
    split
    · rename_i eq
      have z : L=0 := congrArg Prod.fst eq
      have g : gap H M L=0 := congrArg Prod.snd eq
      subst L
      simp [gap] at g
      have e : H=M := by omega
      subst H
      simp [misses]
    · rw [Nat.mul_one]
      exact (Finset.card_filter_le _ _).trans (Finset.card_range B).le
  | succ k ih =>
    have sub (b : Nat) :
        (misses k (2^k*B) (branch (val H (p+L)) b) (branch (val M p) b)).card ≤
          B*Mer322.count k (physical H M L p b) := by
      obtain ⟨A,D,l,r,h,e⟩ := reorient k (2^k*B) H M L p b
      rw [e,h]
      exact ih A D l r
    rw [pow_succ',Nat.mul_assoc,←countPair k H M L p,Nat.mul_add]
    exact (splitBound _ _ _ _).trans (Nat.add_le_add (sub 0) (sub 1))

theorem initialBound (k B : Nat) :
    (misses k (2^k*B) id (fun q => 9*q+2)).card ≤ B*Mer322.count k (2,2) := by
  have h := physicalBound k B 2 0 2 0
  have a : val 2 (0+2) = fun q => 9*q+2 := funext fun q => (initial q).1
  have b : val 0 0 = id := funext fun q => (initial q).2.1
  rw [a,b,(initial 0).2.2,symm] at h
  exact h

theorem injectBound (k N B : Nat) (size : 3*N ≤ 2^k*B) :
    (misses k N (fun i => 3*i+2) (fun i => 27*i+20)).card ≤
      B*Mer322.count k (2,2) := by
  refine le_trans ?_ (initialBound k B)
  apply Finset.card_le_card_of_injOn (fun i => 3*i+2)
  · intro i hi
    obtain ⟨r,h⟩ := Finset.mem_filter.mp hi
    have l := Finset.mem_range.mp r
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    change orbit (3*i+2) k ≠ orbit (9*(3*i+2)+2) k
    rw [show 9*(3*i+2)+2=27*i+20 by omega]
    exact h
  · intro i _ j _ eq
    dsimp only at eq
    omega

theorem indexBound (k N : Nat) :
    (misses k N (fun i => 3*i+2) (fun i => 27*i+20)).card ≤
      (3*N/2^k+1)*Mer322.count k (2,2) := by
  apply injectBound
  have r := Nat.mod_lt (3*N) (show 0<2^k by positivity)
  have e := Nat.mod_add_div (3*N) (2^k)
  rw [Nat.mul_add,Nat.mul_one]
  omega

end Mer323
