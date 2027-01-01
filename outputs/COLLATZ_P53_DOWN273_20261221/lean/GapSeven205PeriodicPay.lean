import GapSeven205WideComplete1107
namespace GapSeven205PeriodicPay
open CollatzCharacterBridge.CoberturaInverted
open GapSeven205ExteriorBase
set_option maxHeartbeats 150000000

def good (a d b e : Nat) : Bool :=
  decide (P53Flex.AffineFlex b e) &&
  GapSeven205Compose.masks.all (fun p => decide (b % Nat.gcd e p.1 ≠ p.2 % Nat.gcd e p.1)) &&
  decide (b%Nat.gcd e R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd e R107Adaptive.row.d) &&
  AutoRank.check P53Balance.weights522 ⟨a,d,b,e⟩ &&
  decide (b%Nat.gcd e 2048 ≠ 73%Nat.gcd e 2048) &&
  decide (b%Nat.gcd e 2048 ≠ 85%Nat.gcd e 2048) &&
  decide (b%Nat.gcd e 16384 ≠ 1107%Nat.gcd e 16384)

theorem direct {a d b e : Nat} (h : Anchors) (t : Nat)
    (ok : good a d b e=true) : Transfer (b+e*t) := by
  unfold good at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hF,hM⟩,hR⟩,hP⟩,h73⟩,h85⟩,h11⟩ := ok
  exact payOutside (a:=a) (d:=d) t h hF hM hR hP h73 h85 h11

def table (a d b e f : Nat) (skip : List Nat) : Bool :=
  (List.range f).all (fun i => (decide (i ∈ skip)) ||
    good (a+d*i) (d*f) (b+e*i) (e*f))

theorem periodic {a d b e f : Nat} {skip : List Nat} (h : Anchors) (t : Nat)
    (hf : 0<f) (ok : table a d b e f skip = true)
    (retained : t%f ∉ skip) : Transfer (b+e*t) := by
  have E := List.all_eq_true.mp ok (t%f) (List.mem_range.mpr (Nat.mod_lt _ hf))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at E
  have weight := E.resolve_left retained
  have P := direct h (t/f) weight
  have eq : b+e*t=(b+e*(t%f))+(e*f)*(t/f) := by
    conv => lhs; rw [← Nat.mod_add_div t f]
    rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eq]
  exact P
#print axioms periodic
end GapSeven205PeriodicPay
