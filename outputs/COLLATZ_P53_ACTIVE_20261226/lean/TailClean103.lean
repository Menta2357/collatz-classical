import TailEvenCleanFrontier
namespace TailClean103
open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean BoundedClean)
open TailBudget (Slack)
open P53Balance (newRank)
open CollatzResidualBase0Rank0Phase103 (a b aX bX aY bY)
set_option maxHeartbeats 1500000
private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm
theorem transfer (j : Nat) (pay : Transfer (b j)) : Transfer (a j) := by
  intro hx
  have hbX := (pathConv (bX j)).mpr ((pathConv (aX j)).mp hx)
  exact (pathConv (aY j)).mpr ((pathConv (bY j)).mp (pay hbX))
theorem clean (j : Nat) (cl : Clean (a j)) : Clean (b j) := by
  unfold Clean a b at *
  omega
theorem reduce (B outer i : Nat) (h : i%128=103) (cl : Clean i)
    (s : Slack (B*2^36) outer i) (bad : ¬Transfer i) :
    ∃ k, Clean k ∧ k%128≠103 ∧ k%2048≠1585 ∧ Slack B outer k ∧ ¬Transfer k := by
  have eq : i=a (i/128) := by unfold a;omega
  let j := i/128
  have eq' : i=a j := eq
  have cl' : Clean (a j) := eq' ▸ cl
  have p := TailEvenBoundedFailure.price 1 (a j) (b j) (by unfold a b;omega)
  simp only [Nat.mul_one] at p
  refine ⟨b j,clean j cl',by unfold b;omega,by unfold b;omega,?_,?_⟩
  · rw [eq'] at s
    unfold Slack at *
    exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4096*B) p) s
  · intro paid
    exact bad (eq'.symm ▸ transfer j paid)
theorem reducePrior (B outer i : Nat) (h : i%128=103) (cl : Clean i)
    (s : Slack (B*2^36) outer i) (bad : ¬Transfer i) :
    ∃ k, Clean k ∧ Slack B outer k ∧ ¬Transfer k ∧
      (CollatzResidualBase0Rank0A11Favorable.PriorAdmitted k ∨ k%54=9) := by
  obtain ⟨k,c,n103,n58,sl,f⟩ := reduce B outer i h cl s bad
  refine ⟨k,c,sl,f,?_⟩
  by_cases p : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted k
  · exact Or.inl p
  · have w := TailEvenCleanFrontier.oldWall k c f p
    unfold TailEvenCleanFrontier.Three at w
    omega
#print axioms transfer
#print axioms clean
#print axioms reduce
#print axioms reducePrior
end TailClean103
