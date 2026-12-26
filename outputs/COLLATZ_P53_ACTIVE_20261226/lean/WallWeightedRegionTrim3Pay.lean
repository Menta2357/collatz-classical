import TailWallCommon27High25V2
import TailM32PairStrict
namespace WallWeightedRegionTrim3Pay
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522 NewDown)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def budget (N outer : Nat) : Prop := 13*2^36*(N+1)<10*newRank outer
abbrev AllLower := WallWeightedRegionStepsV2.AllLower
theorem nonheavy (i : Nat) (h199 : i%256≠199) (h1075 : i%2048≠1075) (h3 : i%32≠3) :
    AutoRank.wt weights522 i≤2^30 := by
  unfold AutoRank.wt
  have H := AutoRank.mono weights522 (fun g=>decide (i%g.m=g.r))
    (fun g=>decide (¬(g.m=256∧g.r=199) ∧ ¬(g.m=2048∧g.r=1075) ∧ ¬(g.m=32∧g.r=3))) (by
      intro g h
      simp only [decide_eq_true_eq] at h ⊢
      refine ⟨?_,?_,?_⟩
      · intro E
        exact h199 (by simpa only [E.1,E.2] using h)
      · intro E
        exact h1075 (by simpa only [E.1,E.2] using h)
      · intro E
        exact h3 (by simpa only [E.1,E.2] using h))
  have L : AutoRank.bound (fun g=>decide (¬(g.m=256∧g.r=199) ∧ ¬(g.m=2048∧g.r=1075) ∧ ¬(g.m=32∧g.r=3))) weights522≤2^30 := by decide +kernel
  exact Nat.le_trans H L
theorem pay199 (i : Nat) (hi : i%256=199)
    (ih : ∀ j,NewDown i j→Transfer j) : Transfer i := by
  have eq : i=199+256*(i/256) := by omega
  rw [eq] at ih ⊢
  let v := i/256
  change Transfer (199+256*v)
  have pay := ih (99+128*v) (AutoRank.sound weights522 ⟨199,256,99,128⟩ (by decide +kernel) v)
  have X := shift_meet ⟨599,768⟩ 5 ⟨299,384⟩ 4 (by decide +kernel) v
  have Y := shift_meet ⟨2693,3456⟩ 7 ⟨5393,6912⟩ 8 (by decide +kernel) v
  dsimp only [Prog.at] at X Y
  rw [show 599+768*v=3*(199+256*v)+2 by omega,
    show 299+384*v=3*(99+128*v)+2 by omega] at X
  rw [show 2693+3456*v=27*(99+128*v)+20 by omega,
    show 5393+6912*v=27*(199+256*v)+20 by omega] at Y
  exact fun hc=>Y (pay (X hc))

theorem smallPay (N outer i : Nat) (B : budget N outer) (all : AllLower outer)
    (hi : 9*(2*i+1)≤65*(N+1)) (tern : i%3≠2) : Transfer i := by
  have W : newRank i≤2^36*(2*i+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ (TailSlack512.weightBound i)
  have L := Nat.mul_le_mul_left (2^36) hi
  have big : 9*newRank i≤65*2^36*(N+1) := by
    have H := Nat.mul_le_mul_left 9 W
    omega
  have pay : ∀ j,NewDown i j→Transfer j := by
    intro j down
    apply all
    unfold NewDown at down
    unfold budget at B
    omega
  by_cases a : i%256=199
  · exact pay199 i a pay
  by_cases b : i%2048=1075
  · exact TailPairStrict.transfer1075 i b pay
  by_cases c : i%32=3
  · exact TailM32Strict.family i c tern pay
  apply all
  have W' : newRank i≤2^30*(2*i+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ (nonheavy i a b c)
  unfold budget at B
  omega

theorem tinyPay (N outer i : Nat) (B : budget N outer) (all : AllLower outer)
    (hi : 2*i+1≤N+1) : Transfer i := by
  apply all
  have W : newRank i≤2^36*(2*i+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ (TailSlack512.weightBound i)
  unfold budget at B
  omega

theorem evenPrice (N outer i : Nat) (B : budget N outer)
    (he : i%2=0) (hi : 2*i+1≤342*(N+1)) : newRank i<newRank outer := by
  have W := TailWallMod3GapR0.rawEven i he
  unfold budget at B
  omega
end WallWeightedRegionTrim3Pay
