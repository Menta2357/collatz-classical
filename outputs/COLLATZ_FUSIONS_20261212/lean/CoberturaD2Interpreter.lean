import CoberturaD2FiniteChain
import CoberturaV4Kernel

namespace CollatzCharacterBridge.CoberturaD2Interpreter

open CoberturaInverted (X Y Converges Transfer)
open CoberturaD2Composition (PhysicalBook)
open CoberturaD2FiniteChain (Chain)
open CoberturaV4Kernel (Affine Move advance label)
open TerrasClock (orbit shortcut oddCount additive)

/-- Reuse the affine arithmetic checker. For P, check the label's residue
    coefficientwise. The auxiliary bound is automatic and carries no IH. -/
def step (a : Affine) : Move → Option Affine
  | .P =>
    let t := label a
    if t.base%3=1 ∧ t.slope%3=0 then advance ⟨t.base+1,t.slope⟩ a .P else none
  | m => advance ⟨0,0⟩ a m

def run (a : Affine) : List Move → Option Affine
  | [] => some a
  | m::ms => (step a m).bind (fun b => run b ms)

private def MoveFacts (a b : Affine) : Move → Prop
    | .E => a.base=2*b.base ∧ a.slope=2*b.slope
    | .O => 3*a.base+1=2*b.base ∧ 3*a.slope=2*b.slope ∧ a.base%2=1 ∧ a.slope%2=0
    | .e => b.base=2*a.base ∧ b.slope=2*a.slope
    | .o => 3*b.base+1=2*a.base ∧ 3*b.slope=2*a.slope ∧ b.base%2=1 ∧ b.slope%2=0
    | .P => let t := label a
            a.base=27*t.base+20 ∧ a.slope=27*t.slope ∧ b.base=3*t.base+2 ∧
            b.slope=3*t.slope

/-- Expose the equations already enforced by the inherited checker. -/
private theorem advance_facts {bound a b : Affine} {m : Move}
    (valid : advance bound a m = some b) : MoveFacts a b m := by
  dsimp only [advance] at valid
  split at valid
  · next accepted =>
    rw [←Option.some.inj valid]
    cases m <;> dsimp only [MoveFacts]
    · exact of_decide_eq_true accepted
    · exact of_decide_eq_true accepted
    · exact of_decide_eq_true accepted
    · exact of_decide_eq_true accepted
    · obtain ⟨aBase, aSlope, bBase, bSlope, _, _⟩ := of_decide_eq_true accepted
      exact ⟨aBase, aSlope, bBase, bSlope⟩
  · contradiction

private theorem even_book {a b : Affine} (h : Nat)
    (base : a.base = 2*b.base) (slope : a.slope = 2*b.slope) :
    PhysicalBook (a.eval h) (b.eval h) 1 0 0 := by
  have equal : a.eval h = 2*b.eval h := by
    simpa only [Nat.one_mul, Nat.add_zero] using
      a.eval_eq b (k := 1) (l := 2) (c := 0) (d := 0) h
        (by simpa only [Nat.one_mul, Nat.add_zero] using base)
        (by simpa only [Nat.one_mul] using slope)
  have even : a.eval h%2 = 0 := by omega
  have notOdd : ¬ a.eval h%2 = 1 := by omega
  have edge := TerrasClock.shortcut_even even
  refine ⟨?_, by simp [oddCount, orbit, notOdd], by simp [additive, orbit, notOdd]⟩
  change shortcut (a.eval h) = b.eval h
  omega

private theorem odd_book {a b : Affine} (h : Nat)
    (base : 3*a.base+1=2*b.base) (slope : 3*a.slope=2*b.slope)
    (oddBase : a.base%2=1) (evenSlope : a.slope%2=0) :
    PhysicalBook (a.eval h) (b.eval h) 1 1 1 := by
  have equal : 3*a.eval h+1 = 2*b.eval h := by
    simpa only [Nat.add_zero] using
      a.eval_eq b (k := 3) (l := 2) (c := 1) (d := 0) h
        (by simpa only [Nat.add_zero] using base) slope
  have odd := a.eval_odd h oddBase evenSlope
  have edge := TerrasClock.shortcut_odd odd
  refine ⟨?_, by simp [oddCount, orbit, odd], by simp [additive, orbit, odd]⟩
  change shortcut (a.eval h) = b.eval h
  omega

private theorem refl_book (n : Nat) : PhysicalBook n n 0 0 0 := ⟨rfl,rfl,rfl⟩

private theorem transfer_move {a b : Affine} {terminal : Nat} (h : Nat)
    (valid : step a .P = some b) (tail : Chain (b.eval h) terminal) :
    Chain (a.eval h) terminal := by
  let t := label a
  change (if t.base%3=1 ∧ t.slope%3=0 then advance ⟨t.base+1,t.slope⟩ a .P else none) =
    some b at valid
  by_cases phase : t.base%3=1 ∧ t.slope%3=0
  · rw [if_pos phase] at valid
    let k : Affine := ⟨t.base/3,t.slope/3⟩
    have tBase : t.base%3 = 1 := phase.1
    have tSlope : t.slope%3 = 0 := phase.2
    have phaseEval : t.eval h = 3*k.eval h + 1 := by
      simpa only [Nat.one_mul, Nat.add_zero] using
        t.eval_eq k (k := 1) (l := 3) (c := 0) (d := 1) h
          (by dsimp only [k]; omega) (by dsimp only [k]; omega)
    obtain ⟨aBase, aSlope, bBase, bSlope⟩ := advance_facts valid
    have atY : a.eval h = Y (t.eval h) := by
      simpa only [Y, Nat.one_mul, Nat.add_zero] using
        a.eval_eq t (k := 1) (l := 27) (c := 0) (d := 20) h
          (by simpa only [Nat.one_mul, Nat.add_zero] using aBase)
          (by simpa only [Nat.one_mul] using aSlope)
    have atX : b.eval h = X (t.eval h) := by
      simpa only [X, Nat.one_mul, Nat.add_zero] using
        b.eval_eq t (k := 1) (l := 3) (c := 0) (d := 2) h
          (by simpa only [Nat.one_mul, Nat.add_zero] using bBase)
          (by simpa only [Nat.one_mul] using bSlope)
    rw [atY, phaseEval]
    rw [atX, phaseEval] at tail
    exact .transfer (k.eval h) tail
  · simp [phase] at valid

private theorem prepend {a b : Affine} {m : Move} {terminal : Nat} (h : Nat)
    (valid : step a m = some b) (tail : Chain (b.eval h) terminal) :
    Chain (a.eval h) terminal := by
  cases m with
  | E =>
    obtain ⟨base, slope⟩ := advance_facts (show advance ⟨0,0⟩ a .E = some b from valid)
    exact .physical (even_book h base slope) (refl_book _) tail
  | O =>
    obtain ⟨base, slope, oddBase, evenSlope⟩ :=
      advance_facts (show advance ⟨0,0⟩ a .O = some b from valid)
    exact .physical (odd_book h base slope oddBase evenSlope) (refl_book _) tail
  | e =>
    obtain ⟨base, slope⟩ := advance_facts (show advance ⟨0,0⟩ a .e = some b from valid)
    exact .physical (refl_book _) (even_book h base slope) tail
  | o =>
    obtain ⟨base, slope, oddBase, evenSlope⟩ :=
      advance_facts (show advance ⟨0,0⟩ a .o = some b from valid)
    exact .physical (refl_book _) (odd_book h base slope oddBase evenSlope) tail
  | P => exact transfer_move h valid tail

theorem run_chain {start finish : Affine} {word : List Move}
    (valid : run start word = some finish) (h : Nat) : Chain (start.eval h) (finish.eval h) := by
  induction word generalizing start with
  | nil =>
    have same : start = finish := Option.some.inj valid
    subst finish
    exact .done _
  | cons m ms ih =>
    cases move : step start m with
    | none => simp [run,move] at valid
    | some next =>
      have rest : run next ms = some finish := by
        simpa only [run,move,Option.bind_some] using valid
      exact prepend h move (ih rest)

/-- A separately supplied bridge reaches the row's start. The final price
    is compared with the original seed even when the row starts elsewhere. -/
theorem exclude_minimal {origin start finish : Affine} {word : List Move} (h : Nat)
    (bridge : Chain (origin.eval h) (start.eval h))
    (valid : run start word = some finish) (restOne : ∀ k, Transfer (3*k+1))
    (positive : 0 < finish.base) (priceBase : finish.base < origin.base)
    (priceSlope : finish.slope ≤ origin.slope)
    (smaller : ∀ n, 0 < n → n < origin.eval h → Converges n) : Converges (origin.eval h) := by
  have positiveAt : 0 < finish.eval h := by
    unfold Affine.eval
    omega
  have atFinish := smaller _ positiveAt (finish.eval_lt origin h priceBase priceSlope)
  exact bridge.transport restOne ((run_chain valid h).transport restOne atFinish)

namespace Row7

def physicalPrefix : List Move := [.O,.e,.e,.e,.e,.e,.e,.o,.e]
def word : List Move := physicalPrefix ++ [.P,.E,.E,.E,.O,.E,.E]

theorem accepted : run ⟨7,20736⟩ word = some ⟨5,13824⟩ := by decide

/-- The physical prefix and the exact Y/X arithmetic still work at 115.
    The label is 546+98304h, in residue 0 rather than residue 1. -/
theorem rejected :
    run ⟨115,20736⟩ physicalPrefix = some ⟨14762,2654208⟩ ∧
    advance ⟨547,98304⟩ ⟨14762,2654208⟩ .P = some ⟨1640,294912⟩ ∧
    label ⟨14762,2654208⟩ = ⟨546,98304⟩ ∧
    run ⟨115,20736⟩ word = none := by decide

theorem exclude_minimal (h : Nat) (restOne : ∀ k, Transfer (3*k+1))
    (smaller : ∀ n, 0 < n → n < 7+20736*h → Converges n) : Converges (7+20736*h) :=
  CoberturaD2Interpreter.exclude_minimal h (.done _) accepted restOne
    (by decide) (by decide) (by decide) smaller

end Row7
end CollatzCharacterBridge.CoberturaD2Interpreter
