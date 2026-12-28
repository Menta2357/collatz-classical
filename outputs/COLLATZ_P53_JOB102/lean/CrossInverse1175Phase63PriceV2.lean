import CrossInverse1175Phase103Diag
namespace CrossInverse1175Phase63PriceV2
open CrossInverse1175GenericTwoLeavesV2
open P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000
def oldLeaf (x : Row) : Prog :=
  ⟨1813+4608*((x.l.a-63)/162),4608*(x.l.d/162)⟩
def Bad (x : Row) : Prop :=
  AutoRank.high weights522 (root x.phase).a (root x.phase).d=1 ∧
  729*(2*(root x.phase).a+1)≤4096*(2*(oldLeaf x).a+1) ∧
  729*(root x.phase).d≤4096*(oldLeaf x).d
instance (x : Row) : Decidable (Bad x) := by unfold Bad; infer_instance
theorem noPay (x : Row) (G : Bad x) (w : Nat) :
    ¬NewDown ((root x.phase).at w) ((oldLeaf x).at w) := by
  obtain ⟨W,A,B⟩ := G
  have K0 := AutoRank.upper weights522 (root x.phase).a (root x.phase).d w
  rw [W] at K0
  have U := Nat.mul_le_mul_right (2*(root x.phase).at w+1) K0
  have K : newRank ((root x.phase).at w)≤2*(root x.phase).at w+1 := by
    simpa only [newRank,AutoRank.rank,Nat.one_mul] using U
  have L := Nat.mul_le_mul_right (2*(oldLeaf x).at w+1)
    (AutoRank.baseBound (fun g => decide (((oldLeaf x).at w)%g.m=g.r)) weights522)
  have J : 2*(oldLeaf x).at w+1≤newRank ((oldLeaf x).at w) := by
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using L
  have B' := Nat.mul_le_mul_right w B
  intro down
  unfold NewDown at down
  simp only [Prog.at,Nat.mul_add,Nat.mul_assoc] at A B' K J down
  omega
theorem allBad : (repair103.all (fun x => decide (Bad x)))=true := by decide +kernel
theorem every (x : Row) (M : x∈repair103) (w : Nat) : ¬NewDown ((root x.phase).at w) ((oldLeaf x).at w) :=
  noPay x (of_decide_eq_true (List.all_eq_true.mp allBad x M)) w
end CrossInverse1175Phase63PriceV2
