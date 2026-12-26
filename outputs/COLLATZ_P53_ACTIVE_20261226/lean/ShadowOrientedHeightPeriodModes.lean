import ShadowOrientedHeightPeriod
namespace ShadowOrientedHeightPeriodModes
open ShadowOrientedHeightPeriod
set_option maxHeartbeats 1500000

def mode (n s : Nat) : Book := ⟨n+22,3^(n+16+s),1⟩

theorem modeGrow (n s : Nat) : 2^(mode n s).e≤(mode n s).p := by
  have H : 2^n≤3^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
  have M : (2:Nat)^22≤3^16 := by decide
  have K : 0<3^s := Nat.pow_pos (by decide)
  unfold mode
  dsimp
  rw [Nat.pow_add (a:=2),Nat.pow_add (a:=3),Nat.pow_add (a:=3)]
  have G := Nat.mul_le_mul H M
  have F := Nat.mul_le_mul_left (3^n*3^16) K
  simp only [Nat.mul_one] at F
  exact Nat.le_trans G F

theorem modeOdd (n s : Nat) : (mode n s).p%2=1 := by
  simp [mode,Nat.pow_mod]

theorem bookProps (n : Nat) : ∀ ss : List Nat,
    2^(book (ss.map (mode n))).e≤(book (ss.map (mode n))).p ∧
    (book (ss.map (mode n))).p%2=1 ∧
    (ss≠[] → 0<(book (ss.map (mode n))).e ∧ 0<(book (ss.map (mode n))).b) := by
  intro ss
  induction ss with
  | nil => simp [book]
  | cons s ss ih =>
    let w := book (ss.map (mode n))
    have G := modeGrow n s
    have O := modeOdd n s
    have W : 0<w.p := by
      have := ih.2.1
      change w.p%2=1 at this
      omega
    refine ⟨?_,?_,?_⟩
    · change 2^((mode n s).e+w.e)≤w.p*(mode n s).p
      rw [Nat.pow_add,Nat.mul_comm w.p]
      exact Nat.mul_le_mul G ih.1
    · change (w.p*(mode n s).p)%2=1
      rw [Nat.mul_mod,ih.2.1,O]
    · intro _
      change 0<(mode n s).e+w.e ∧ 0<w.p*(mode n s).b+2^(mode n s).e*w.b
      simp only [mode,Nat.mul_one]
      omega

/-- All fixed-height (h=n+20) arbitrary nonempty words of modes,
    including different modes, obey the periodic exclusion. -/
theorem noPeriodicModes (n : Nat) (ss : List Nat) (nonempty : ss≠[]) (c : Nat) :
    ¬∀ k, ∃ d, Repeat (ss.map (mode n)) k c d := by
  have H := bookProps n ss
  exact noPeriodic _ (H.2.2 nonempty).1 H.1 H.2.1 (H.2.2 nonempty).2 c
end ShadowOrientedHeightPeriodModes
