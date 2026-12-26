import TailH200JointBypass
namespace TailH200JointPrice
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open TailBudget (Slack)
open TailH200JointBypass
set_option maxHeartbeats 1500000
private theorem highOne (p : Prog) (hp : p ∈ leaves) :
    AutoRank.high weights522 p.a p.d = 1 := by
  simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem exactSize (p : Prog) (v : Nat) (hp : p ∈ leaves) :
    2*p.at v+1 ≤ 24576*(2*root.at v+1) := by
  simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [root, Prog.at, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] <;> omega
theorem price (p : Prog) (v : Nat) (hp : p ∈ leaves) :
    newRank (p.at v) ≤ 24576*newRank (root.at v) := by
  have h := AutoRank.upper weights522 p.a p.d v
  rw [highOne p hp] at h
  have wj : newRank (p.at v) ≤ 2*p.at v+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*p.at v+1) h
  have wo : 2*root.at v+1 ≤ newRank (root.at v) := by
    have h := Nat.mul_le_mul_right (2*root.at v+1)
      (AutoRank.baseBound (fun g => decide (root.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using h
  exact Nat.le_trans wj (Nat.le_trans (exactSize p v hp) (Nat.mul_le_mul_left _ wo))
theorem failure (B outer v : Nat) (s : Slack (B*24576) outer (root.at v)) (bad : ¬Transfer (root.at v)) :
    ∃ p, p ∈ leaves ∧ Slack B outer (p.at v) ∧ ¬Transfer (p.at v) := by
  apply Classical.byContradiction
  intro h
  apply bad
  apply transfer v
  intro p hp
  apply Classical.byContradiction
  intro bp
  apply h
  refine ⟨p,hp,?_,bp⟩
  unfold Slack at s ⊢
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4096*B) (price p v hp)) s
#print axioms price
#print axioms failure
end TailH200JointPrice
