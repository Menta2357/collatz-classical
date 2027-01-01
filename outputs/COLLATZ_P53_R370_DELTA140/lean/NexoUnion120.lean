import NexoOrigin116b
import NexoPay115
import NexoPay118
import NexoSkip113
import NexoLower114
import K2Old117
namespace NexoUnion120
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open K2Origin112 (Root Below)
open P53Balance (newRank)
open NexoRest51 (Corridor Outside)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192
def New (i : Nat) := ∃ z, 9*i+7=2^5336*NexoAffine107.u z
def Both (i : Nat) := Corridor i ∨ New i
def Remaining := Rest (fun j => K2Golden149.Updated j ∨ Both j)
abbrev Cone (i : Nat) := NexoStrictCone.Cone newRank LiveNow K17FirstTwo.Candidate Transfer i
theorem phase (i : Nat) (h : Both i) : i%2048=1137 := by
  rcases h with old|⟨z,e⟩
  · exact NexoRest51.phase i old
  · exact K2Admit1137.phase i (by rw [e];exact dvd_mul_of_dvd_left (by decide +kernel : 2^28 ∣ 2^5336) _)
theorem oldRows : K2Assembly320.rows.all (fun n => decide (n ∈ NexoPay118.rows))=true := by decide +kernel
theorem newRows : NexoSkip113.pending.all (fun n => decide (n ∈ NexoLower114.rows ∨ n ∈ NexoPay115.rows))=true := by decide +kernel
theorem oldPay (i z : Nat) (root : Root i z) (cone : Cone i) : K2Assembly320.Other84 z := by
  constructor
  · have d : 2^28 ∣ 9*NexoCorridor50.J z+7 := by
      rw [NexoCorridor50.jbook]
      exact dvd_mul_of_dvd_left (by decide +kernel : 2^28 ∣ 2^1102) _
    apply NexoCone104.pay i _ cone d
    have lb : 1*(2*NexoCorridor50.J z+1) ≤ newRank (NexoCorridor50.J z) := Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (NexoCorridor50.J z%g.m=g.r)) P53Balance.weights522)
    exact budget _ _ _ (NexoWall58.jSlack i z root) lb
  · intro n hn
    apply NexoPay118.allPaid n (of_decide_eq_true (List.all_eq_true.mp oldRows n hn)) i z _ cone
    have H : (9*i+7)*2^99=NexoMatch42.C*NexoBase43.v z+NexoMatch42.D := by
      unfold Root at root
      rw [root,←Nat.pow_add,←NexoBase43.base]
      congr 1
      unfold K2Period.exp
      have hb : K2Period.m0≥5335 := by decide +kernel
      omega
    rw [H]
    unfold NexoBridge71.A NexoBridge71.B NexoBase43.v
    ring
where
  budget (a b j : Nat) (h : 4096*2^490*b<729*a) (lo : 1*(2*j+1)≤b) :
      2^36*(756682*(j+1)+1)<a := by omega
theorem newPay (i z : Nat) (e : 9*i+7=2^5336*NexoAffine107.u z) (cone : Cone i) : Transfer i := by
  intro hx
  have p := NexoSkip113.start z ((NexoAffine107.anchor i z e).mp hx) (NexoSkip113.payOne z (by
    intro n hn
    have a := of_decide_eq_true (List.all_eq_true.mp newRows n hn)
    rcases a with l|r
    · exact NexoLower114.pay i z n e cone (List.all_eq_true.mp NexoLower114.valid n l)
    · exact NexoPay115.allPaid n r i z (NexoOrigin116.ledger i z e) cone))
  have cr := NexoOrigin116.reach z p
  have x := (converges_shift (X (NexoOrigin116.J z)) 1102).mp ((NexoJ47.left _ _ (NexoOrigin116.jbook z)).symm ▸ cr)
  have y := (converges_shift (Y (NexoOrigin116.J z)) (1216+5338)).mpr (NexoOrigin116.payJ i z e cone x)
  rw [NexoRight109.right z i _ _ e (NexoOrigin116.jbook z) (NexoOrigin116.book z)] at y
  exact (converges_shift _ _).mp y
theorem restore (rem : Remaining) : K2Golden149.Remaining := by
  have aux : ∀ b i, LiveNow i → Both i → newRank i < b → Transfer i := by
    intro b
    induction b with
    | zero => intro i _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ b ih =>
      intro i _ ci hi
      have low : Below Both i := fun j lj cj lt => ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
      have cone := K2Band.cone Both phase (K2Old117.extra Both rem) i low
      rcases ci with ⟨z,h⟩|⟨z,h⟩
      · exact K2Old117.step Both phase rem i z h low (oldPay i z h cone)
      · exact newPay i z h cone
  intro i li old
  by_cases ci : Both i
  · exact aux (newRank i+1) i li ci (Nat.lt_succ_self _)
  · exact rem i li (fun bad => bad.elim old ci)
theorem remaining_iff : Outside ↔ Remaining :=
  ⟨fun old i li off => old i li (fun h => h.elim (fun p => off (.inl p)) (fun p => off (.inr (.inl p)))),
    fun h i li off => restore h i li (fun p => off (.inl p))⟩
end NexoUnion120
