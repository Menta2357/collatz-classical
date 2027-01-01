import FacundoSignedRationalGapZeroNetV2
namespace FacundoSignedRationalGapZeroCRT
open Phase85Unweighted ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicSignedOddRunUniformV2
set_option maxHeartbeats 800000
def K (n : Nat) := if n=4 then 55 else 56
def b0 (n : Nat) := if n=4 then 34230027028104903 else 12075277087451455
def residue (n : Nat) := if n=4 then 8012278670557175 else 16024557341114351
def period (r : Row) (n : Nat) := r.sep+2*68+1+K n
theorem constants (n : Nat) (N : n=4 ∨ n=5) :
    b0 n<2^(K n) ∧ (b0 n)%2=1 ∧ (3^68*b0 n)%2^(K n)=residue n := by
  rcases N with rfl|rfl <;> decide +kernel
theorem normalize (n u : Nat) (N : n=4 ∨ n=5)
    (U : u%2^(K n)=residue n) :
    ∃ v, u+1=2^(n-1)*c 34 (FacundoSignedRationalGapZero.dd v) := by
  refine ⟨u/2^(K n),?_⟩
  have E := Nat.mod_add_div u (2^(K n))
  rw [U] at E
  rcases N with rfl|rfl
  · simp [K,residue] at E ⊢
    unfold c FacundoSignedRationalGapZero.dd
    omega
  · simp [K,residue] at E ⊢
    unfold c FacundoSignedRationalGapZero.dd
    omega
theorem uniform (r : Row) (rm : r∈entries) (n : Nat) (N : n=4 ∨ n=5) :
  ∃ t0, t0<2^(period r n) ∧ ∀ w : Nat, ∃ b v,
    b%2=1 ∧
    r.e.base.at (t0+2^(period r n)*w)+1=2^r.sep*(1+2*(4^68*b)) ∧
    3^68*b+1=2^(n-1)*c 34 (FacundoSignedRationalGapZero.dd v) := by
  obtain ⟨bl,bo,br⟩ := constants n N
  obtain ⟨t0,lt,J⟩ := ShadowBurdaDyadicSignedBridge19Lift.lift r rm 68 (K n) (b0 n) bl
  refine ⟨t0,lt,?_⟩
  intro w
  obtain ⟨b,G,B⟩ := J w
  have M : (3^68*b)%2^(K n)=residue n := by
    rw [Nat.mul_mod (3^68) b,B]
    rw [Nat.mul_mod (3^68) (b0 n),Nat.mod_eq_of_lt bl] at br
    exact br
  obtain ⟨v,V⟩ := normalize n (3^68*b) N M
  have F := Nat.mod_mod_of_dvd b (show 2∣2^(K n) by rcases N with rfl|rfl <;> decide +kernel)
  rw [B,bo] at F
  exact ⟨b,v,F.symm,G,V⟩
end FacundoSignedRationalGapZeroCRT
