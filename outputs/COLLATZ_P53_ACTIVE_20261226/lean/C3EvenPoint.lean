import C3EvenCRT
namespace C3EvenPoint
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Q19All (K low)
open Q19Point (GoodPoint congested decoder)
open P53Balance (weights522)
open C3EvenCRT (lowPlus)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
private theorem point (r m t : Nat) (h : t%m=r)
    (ok : congested (Q19All.slice r m)=[] ∧ AutoRank.high weights522 (Q19All.slice r m).a (Q19All.slice r m).d ≤ 567) :
    GoodPoint (Q19All.K.at t) := by
  have eq : Q19All.K.at t=(Q19All.slice r m).at (t/m) := by
    dsimp only [Q19All.slice,Prog.at]
    rw [Nat.mul_assoc, Nat.add_assoc,← Nat.mul_add,← h,Nat.mod_add_div]
  rw [eq,decoder]
  refine ⟨?_,?_,Nat.le_trans (AutoRank.upper weights522 _ _ _) ok.2⟩
  · dsimp [Q19All.slice,Q19All.K,Prog.at];omega
  · rw [ok.1];rfl

private theorem residue (w : Nat) : lowPlus.at w=3+57*w+64*(lowPlus.a/64+lowPlus.d/64*w) := by
  dsimp [lowPlus,low,Prog.at];omega

theorem seedPoint {w n d : Nat} (eq : lowPlus.at w=2^n*d)
    (g : (3^n*d)%512=79 ∨ (3^n*d)%16384=13451) : GoodPoint (Q19All.K.at (2*w)) := by
  rw [residue] at eq
  have hs : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ 6≤n := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|hi
  · rcases g with g|g
    · exact point 88 128 (2*w) (by omega) (by decide +kernel)
    · exact point 16 128 (2*w) (by omega) (by decide +kernel)
  · rcases g with g|g
    · exact point 126 128 (2*w) (by omega) (by decide +kernel)
    · exact point 78 128 (2*w) (by omega) (by decide +kernel)
  · rcases g with g|g
    · exact point 66 128 (2*w) (by omega) (by decide +kernel)
    · exact point 34 128 (2*w) (by omega) (by decide +kernel)
  · rcases g with g|g
    · exact point 26 128 (2*w) (by omega) (by decide +kernel)
    · exact point 90 128 (2*w) (by omega) (by decide +kernel)
  · exact point 42 128 (2*w) (by omega) (by decide +kernel)
  · exact point 10 128 (2*w) (by omega) (by decide +kernel)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.pow_add,Nat.mul_assoc] at eq
    exact point 74 128 (2*w) (by omega) (by decide +kernel)
end C3EvenPoint
