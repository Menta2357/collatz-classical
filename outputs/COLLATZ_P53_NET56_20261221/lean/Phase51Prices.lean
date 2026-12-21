import Phase51Routes

namespace CheckPhase51Prices
open P53Balance (NewDown weights522)
open R107Adaptive (rows523)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

-- This is only an index of the ten representatives in the physical proof.
-- No such row is appended to rows523.
def refs : List Four.Row := [
  ⟨51,6144,22501,2654208⟩, ⟨51,6144,2811,331776⟩,
  ⟨51,6144,3745,442368⟩, ⟨51,6144,415,49152⟩,
  ⟨4147,6144,4247473,6291456⟩, ⟨4147,6144,50969683,75497472⟩,
  ⟨4147,6144,12742411,18874368⟩, ⟨4147,6144,2687833,3981312⟩,
  ⟨4147,6144,298647,442368⟩, ⟨4147,6144,1592787,2359296⟩]

def small (e : Four.Row) : Bool :=
  decide (AutoRank.high weights522 e.b e.s = 1 ∧ e.a % 2048 = 51 ∧ e.d % 2048 = 0 ∧
    2*e.b+1 ≤ 12290*(2*e.a+1) ∧ 2*e.s ≤ 12290*(2*e.d))

def reserve (e : Four.Row) : Bool :=
  if e.b % Nat.gcd e.s 2048 = 51 % Nat.gcd e.s 2048 then
    let w := AutoRank.low weights522 e.a e.d
    decide (4096*(12290*(2*e.b+1)) < 729*(w*(2*e.a+1)) ∧
      4096*(12290*(2*e.s)) ≤ 729*(w*(2*e.d)))
  else true

theorem smallOK : refs.all small = true := by decide +kernel
theorem reserveOK : rows523.all reserve = true := by decide +kernel

theorem bound {i j : Nat} (h : AutoRank.Edge refs j i) :
    i % 2048 = 51 ∧ AutoRank.rank weights522 j ≤ 12290*(2*i+1) := by
  obtain ⟨e,he,t,rfl,rfl⟩ := h
  have v := List.all_eq_true.mp smallOK e he
  simp only [small, decide_eq_true_eq] at v
  obtain ⟨hi,ha,hd,h0,hs⟩ := v
  constructor
  · have hm : e.d*t%2048=0 := by rw [Nat.mul_mod,hd,Nat.zero_mul,Nat.zero_mod]
    rw [Nat.add_mod,hm,Nat.add_zero,Nat.mod_mod,ha]
  · have hw := AutoRank.upper weights522 e.b e.s t
    rw [hi] at hw
    refine Nat.le_trans (Nat.mul_le_mul_right _ hw) ?_
    rw [Nat.one_mul,AutoRank.expand 12290,show 2*(e.b+e.s*t)+1 = (2*e.b+1)+(2*e.s)*t by
      rw [Nat.mul_assoc 2 e.s t,Nat.mul_add]; omega]
    exact Nat.add_le_add h0 (Nat.mul_le_mul_right t hs)

theorem substitute {p i j : Nat} (entry : AutoRank.Edge rows523 i p)
    (link : AutoRank.Edge refs j i) : NewDown p j := by
  obtain ⟨phase,hb⟩ := bound link
  obtain ⟨e,he,t,rfl,rfl⟩ := entry
  have meet : e.b % Nat.gcd e.s 2048 = 51 % Nat.gcd e.s 2048 := by
    exact Decidable.byContradiction (fun h => Four.affineAvoid h phase)
  have v := List.all_eq_true.mp reserveOK e he
  simp only [reserve,if_pos meet,decide_eq_true_eq] at v
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hb) ?_
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729
    (Nat.mul_le_mul_right _ (AutoRank.lower weights522 e.a e.d t)))
  have hs := Nat.mul_le_mul_right t v.2
  rw [Nat.mul_assoc 4096, Nat.mul_assoc 729] at hs
  rw [AutoRank.expand,AutoRank.expand,Nat.mul_add 4096,Nat.mul_add 729]
  exact Nat.add_lt_add_of_lt_of_le v.1 hs

#print axioms substitute
end CheckPhase51Prices
