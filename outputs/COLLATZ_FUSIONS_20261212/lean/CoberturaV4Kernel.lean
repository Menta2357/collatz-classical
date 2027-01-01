import CoberturaInverted

namespace CollatzCharacterBridge.CoberturaV4Kernel

open TerrasClock (shortcut orbit)

abbrev X := CoberturaInverted.X
abbrev Y := CoberturaInverted.Y
abbrev C := CoberturaInverted.Converges
abbrev Transfer := CoberturaInverted.Transfer

def IH (v : Nat) : Prop := ∀ t<v, Transfer t
def Region (v : Nat) : Prop := ∀ s, 0<s → 171*(s+1)<v → C s

theorem ih_mono {u v : Nat} (h : IH v) (bound : u≤v) : IH u :=
  fun t ht => h t (Nat.lt_of_lt_of_le ht bound)

theorem region_mono {u v : Nat} (h : Region v) (bound : u≤v) : Region u :=
  fun s pos hs => h s pos (Nat.lt_of_lt_of_le hs bound)

theorem C_step (x : Nat) : C (shortcut x) ↔ C x :=
  CoberturaInverted.converges_shift x 1

structure Affine where
  base : Nat
  slope : Nat
  deriving DecidableEq

def Affine.eval (f : Affine) (n : Nat) : Nat := f.base+f.slope*n

theorem Affine.eval_eq (a b : Affine) {k l c d : Nat} (n : Nat)
    (base : k*a.base+c=l*b.base+d) (slope : k*a.slope=l*b.slope) :
    k*a.eval n+c=l*b.eval n+d := by
  simp only [Affine.eval,Nat.mul_add,←Nat.mul_assoc]
  rw [slope]
  omega

theorem Affine.eval_lt (a b : Affine) (n : Nat) (base : a.base<b.base)
    (slope : a.slope≤b.slope) : a.eval n<b.eval n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right base _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right n slope) _)

theorem Affine.eval_odd (a : Affine) (n : Nat) (base : a.base%2=1)
    (slope : a.slope%2=0) : a.eval n%2=1 := by
  rw [Affine.eval,Nat.add_mod,Nat.mul_mod,slope,base]
  simp

/-- Each physical letter names its parity and direction in the displayed
route. P steps from a target Y(t) to a source X(t). -/
inductive Move where
  | E | O | e | o | P
  deriving DecidableEq

def label (a : Affine) : Affine := ⟨(a.base-20)/27,a.slope/27⟩

private def candidate (a : Affine) : Move → Affine
  | .E => ⟨a.base/2,a.slope/2⟩
  | .O => ⟨(3*a.base+1)/2,(3*a.slope)/2⟩
  | .e => ⟨2*a.base,2*a.slope⟩
  | .o => ⟨(2*a.base-1)/3,(2*a.slope)/3⟩
  | .P => let t := label a; ⟨3*t.base+2,3*t.slope⟩

private def accepts (v a b : Affine) : Move → Bool
  | .E => decide (a.base=2*b.base ∧ a.slope=2*b.slope)
  | .O => decide (3*a.base+1=2*b.base ∧ 3*a.slope=2*b.slope ∧
                    a.base%2=1 ∧ a.slope%2=0)
  | .e => decide (b.base=2*a.base ∧ b.slope=2*a.slope)
  | .o => decide (3*b.base+1=2*a.base ∧ 3*b.slope=2*a.slope ∧
                    b.base%2=1 ∧ b.slope%2=0)
  | .P => let t := label a
          decide (a.base=27*t.base+20 ∧ a.slope=27*t.slope ∧
                  b.base=3*t.base+2 ∧ b.slope=3*t.slope ∧
                  t.base<v.base ∧ t.slope≤v.slope)

def advance (v a : Affine) (letter : Move) : Option Affine :=
  let b := candidate a letter
  if accepts v a b letter then some b else none

/-- The arithmetic checker works with coefficients, proving a whole
progression when it accepts a word rather than evaluating sample seeds. -/
def run (v : Affine) (a : Affine) : List Move → Option Affine
  | [] => some a
  | p::ps => (advance v a p).bind (fun b => run v b ps)

private theorem affineEven {a b : Affine} (n : Nat)
    (base : a.base=2*b.base) (slope : a.slope=2*b.slope) :
    shortcut (a.eval n)=b.eval n := by
  have eq : a.eval n=2*b.eval n := by
    simpa only [Nat.one_mul,Nat.add_zero] using
      a.eval_eq b (k:=1) (l:=2) (c:=0) (d:=0) n
        (by simpa only [Nat.one_mul,Nat.add_zero] using base)
        (by simpa only [Nat.one_mul] using slope)
  have even : a.eval n%2=0 := by omega
  have e := TerrasClock.shortcut_even even
  omega

private theorem affineOdd {a b : Affine} (n : Nat)
    (base : 3*a.base+1=2*b.base) (slope : 3*a.slope=2*b.slope)
    (oddBase : a.base%2=1) (evenSlope : a.slope%2=0) :
    shortcut (a.eval n)=b.eval n := by
  have eq : 3*a.eval n+1=2*b.eval n := by
    simpa only [Nat.add_zero] using
      a.eval_eq b (k:=3) (l:=2) (c:=1) (d:=0) n
        (by simpa only [Nat.add_zero] using base) slope
  have e := TerrasClock.shortcut_odd (a.eval_odd n oddBase evenSlope)
  omega

private theorem apply_move {v a b : Affine} {letter : Move}
    (valid : accepts v a b letter=true) (n : Nat) (ih : IH (v.eval n)) :
    C (b.eval n) → C (a.eval n) := by
  intro source
  cases letter with
  | E =>
    obtain ⟨base,slope⟩ := of_decide_eq_true valid
    exact (C_step _).mp ((affineEven n base slope).symm ▸ source)
  | O =>
    obtain ⟨base,slope,oddBase,evenSlope⟩ := of_decide_eq_true valid
    exact (C_step _).mp ((affineOdd n base slope oddBase evenSlope).symm ▸ source)
  | e =>
    obtain ⟨base,slope⟩ := of_decide_eq_true valid
    exact affineEven n base slope ▸ (C_step _).mpr source
  | o =>
    obtain ⟨base,slope,oddBase,evenSlope⟩ := of_decide_eq_true valid
    exact affineOdd n base slope oddBase evenSlope ▸ (C_step _).mpr source
  | P =>
    let t := label a
    have facts : a.base=27*t.base+20 ∧ a.slope=27*t.slope ∧
        b.base=3*t.base+2 ∧ b.slope=3*t.slope ∧ t.base<v.base ∧ t.slope≤v.slope :=
      of_decide_eq_true valid
    obtain ⟨aBase,aSlope,bBase,bSlope,lt,le⟩ := facts
    have ay : a.eval n=Y (t.eval n) := by
      change a.eval n=27*t.eval n+20
      simpa only [Nat.one_mul,Nat.add_zero] using
        a.eval_eq t (k:=1) (l:=27) (c:=0) (d:=20) n
          (by simpa only [Nat.one_mul,Nat.add_zero] using aBase)
          (by simpa only [Nat.one_mul] using aSlope)
    have bx : b.eval n=X (t.eval n) := by
      change b.eval n=3*t.eval n+2
      simpa only [Nat.one_mul,Nat.add_zero] using
        b.eval_eq t (k:=1) (l:=3) (c:=0) (d:=2) n
          (by simpa only [Nat.one_mul,Nat.add_zero] using bBase)
          (by simpa only [Nat.one_mul] using bSlope)
    rw [ay]
    apply ih _ (t.eval_lt v n lt le)
    change C (X (t.eval n))
    rwa [bx] at source

private theorem advance_sound {v a b : Affine} {letter : Move}
    (valid : advance v a letter=some b) (n : Nat) (ih : IH (v.eval n)) :
    C (b.eval n) → C (a.eval n) := by
  by_cases good : accepts v a (candidate a letter) letter=true
  · have eq : candidate a letter=b := Option.some.inj (by simpa only [advance,if_pos good] using valid)
    subst b
    exact apply_move good n ih
  · simp [advance,good] at valid

theorem run_sound {v start finish : Affine} {word : List Move}
    (h : run v start word=some finish) (n : Nat) (ih : IH (v.eval n)) :
    C (finish.eval n) → C (start.eval n) := by
  induction word generalizing start with
  | nil =>
    have eq : start=finish := Option.some.inj h
    rw [eq]
    exact id
  | cons p ps inductionHyp =>
    cases hStep : advance v start p with
    | none => simp [run,hStep] at h
    | some middle =>
      have hRest : run v middle ps=some finish := by simpa only [run,hStep,Option.bind_some] using h
      intro c
      exact advance_sound hStep n ih (inductionHyp hRest c)

theorem two_pow_converges (k n : Nat) : C (2^k*n) ↔ C n := by
  induction k with
  | zero => simp
  | succ k inductionHyp =>
    have eq : 2^(k+1)*n=2*(2^k*n) := by rw [Nat.pow_succ]; ac_rfl
    have edge : shortcut (2*(2^k*n))=2^k*n := by
      have even : (2*(2^k*n))%2=0 := by omega
      have rule := TerrasClock.shortcut_even even
      omega
    rw [eq,←(C_step (2*(2^k*n))),edge,inductionHyp]

theorem even_seven (m : Nat) : C (Y (256*m+4)) ↔ C (54*m+1) := by
  have eq : Y (256*m+4)=2^7*(54*m+1) := by change 27*(256*m+4)+20=2^7*(54*m+1); omega
  rw [eq,two_pow_converges]

end CollatzCharacterBridge.CoberturaV4Kernel
