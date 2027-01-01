import CoberturaD2Interpreter
import NexoRegionOddRun

namespace CollatzCharacterBridge.CoberturaD2RestOneTable

open CoberturaInverted (Converges Transfer converges_shift)
open CoberturaD2FiniteChain (Chain)
open CoberturaD2Interpreter (run run_chain)
open CoberturaV4Kernel (Affine Move)
open NexoRegionOddRun (oddRun_endpoint)
open TerrasClock (orbit shortcut shortcut_even shortcut_odd)

structure Word where
  startsAtM : Bool
  moves : List Move

def origin (r : Nat) : Affine := ⟨r,20736⟩

def Word.start (w : Word) (n : Affine) : Affine :=
  if w.startsAtM then ⟨2*n.base+1,2*n.slope⟩ else n

def residue (i : Nat) : Nat := 12*(i/2) + if i%2=0 then 3 else 7

/-- A nonzero suffix code is accepted only at the tabulated power endpoint.
    The interpreter checks the extra physical even edges as well. -/
def normalize (n raw : Affine) : Nat → Option Affine
  | 0 => some raw
  | j+1 =>
    if raw.base = 2^j*(n.base+1) ∧ raw.slope = 2^j*n.slope then
      run raw (List.replicate (j+1) .E)
    else none

def checkWord (n : Affine) (w : Word) (halves : Nat) : Option Affine := do
  let raw ← run (w.start n) w.moves
  let z ← normalize n raw halves
  if 0 < z.base ∧ z.base < n.base ∧ z.slope ≤ n.slope then some z else none

/-- Catalogue of residue-one words in the source order.
    Source verifier SHA-256 79f0dfd7638c0bc2156020086e2d4206ce9b9a310821b513c6685d4c8e3a0f1c. -/
def words : Array Word := #[
  ⟨false, [.O,.O,.E,.E]⟩,
  ⟨false, [.e,.o,.o]⟩,
  ⟨false, [.O,.O,.E,.O,.P]⟩,
  ⟨false, [.O,.O,.O,.E,.E]⟩,
  ⟨false, [.O,.O,.O,.O,.E,.E,.o]⟩,
  ⟨false, [.O,.O,.E,.O,.E]⟩,
  ⟨false, [.O,.O,.O,.E,.O,.E,.E]⟩,
  ⟨false, [.O,.O,.O,.O,.O,.E,.E,.o,.e,.o,.o,.o]⟩,
  ⟨true, [.O,.e,.e,.P,.E]⟩,
  ⟨false, [.O,.O,.e,.e,.e,.e,.o,.e,.P,.E,.E,.E]⟩,
  ⟨true, [.O,.P]⟩,
  ⟨false, [.O,.e,.e,.P]⟩,
  ⟨true, [.O,.O,.e,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O]⟩,
  ⟨true, [.O,.e,.e,.e,.e,.e,.e,.P,.E,.O,.O,.O,.E,.O,.O,.E,.O,.e,.e,.o,.o,.e,.e,.o,.e,.o,.e,.P,.E,.E,.E,.E,.E,.O]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.o,.e,.P,.E,.E,.O,.E,.O,.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.o,.P,.O,.O,.O,.E,.E,.O,.E,.O,.e,.e,.o,.o,.e,.e,.o,.e,.o,.e,.P,.E,.E,.E,.E,.E,.O]⟩,
  ⟨false, [.O,.e,.e,.e,.e,.e,.e,.P,.E,.O,.O,.O,.E,.O,.O,.E,.O,.e,.e,.o,.o,.e,.e,.o,.e,.o,.e,.P,.E,.E,.E,.E,.E]⟩,
  ⟨false, [.O,.e,.e,.o,.P]⟩,
  ⟨false, [.O,.e,.e,.e,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.E,.E]⟩,
  ⟨false, [.O,.e,.e,.e,.e,.e,.e,.P,.E,.O,.O,.O,.E,.O,.O,.O,.E,.E,.P]⟩,
  ⟨false, [.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.e,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.E,.E,.O,.E,.O,.P,.E,.E]⟩,
  ⟨false, [.O,.O,.E,.O,.O,.e,.e,.e,.e,.o,.e,.o,.e,.e,.e,.e,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.E,.E,.O,.E,.O,.P]⟩,
  ⟨false, [.O,.O,.O,.E,.O,.E,.O,.E]⟩,
  ⟨false, [.O,.O,.O,.E,.O,.O,.E,.E]⟩,
  ⟨false, [.O,.O,.O,.O,.E,.O,.E,.E]⟩,
  ⟨false, [.O,.O,.O,.O,.O,.O,.E,.E,.o,.e,.o,.o,.o,.o]⟩,
  ⟨true, [.O,.O,.O,.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.e,.e,.o,.P,.O,.O,.E,.E,.o,.e,.e,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.P,.E,.O]⟩,
  ⟨true, [.e,.P]⟩,
  ⟨true, [.e,.o,.o,.o,.o]⟩,
  ⟨true, [.O,.e,.e,.o,.P]⟩,
  ⟨true, [.O,.e,.e,.e,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.E,.E,.o]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.P,.e,.e,.P,.E,.O,.E,.E,.o]⟩,
  ⟨true, [.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.o,.e,.P,.E,.E,.E,.E,.E,.O,.O]⟩,
  ⟨true, [.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.o,.o,.P,.O,.E,.O,.P,.E,.E,.E]⟩,
  ⟨true, [.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.P,.e,.e,.o,.e,.P,.E,.E,.E,.O,.E,.O]⟩,
  ⟨true, [.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.P,.E,.O,.e,.e,.e,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.P,.E,.O,.E,.O]⟩,
  ⟨false, [.O,.e,.e,.o,.e,.e,.e,.e,.e,.e,.P,.E,.O,.O,.O,.E,.O,.O,.O,.O,.E,.O,.e,.e,.o,.o,.o,.o,.e,.e,.o,.e,.o,.e,.P,.E,.E,.E,.E,.E,.O,.E,.E]⟩,
  ⟨true, [.O,.e,.e,.o,.e,.e,.e,.e,.e,.e,.P,.E,.O,.O,.O,.E,.O,.O,.O,.O,.E,.O,.e,.e,.o,.o,.o,.o,.e,.e,.o,.e,.o,.e,.P,.E,.E,.E,.E,.E,.O,.E,.E,.O]⟩,
  ⟨true, [.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.P,.E,.O,.e,.e,.o,.P,.O,.O,.E,.E,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.P,.E,.E,.o,.o]⟩,
  ⟨false, [.O,.O,.O,.E,.O,.O,.e,.e,.e,.e,.o,.e,.o,.e,.o,.e,.P]⟩,
  ⟨false, [.O,.O,.O,.E,.O,.O,.e,.e,.e,.e,.o,.e,.o,.e,.o,.e,.e,.e,.o,.P,.O,.O,.E,.O,.E,.O,.E,.O,.E,.O,.O,.E,.O,.e,.e,.o,.o,.e,.e,.o,.e,.o,.o,.P,.O,.E,.O,.P]⟩,
  ⟨false, [.e,.e,.e,.e,.e,.e,.e,.e,.e,.P,.E,.O,.O,.O,.E,.O,.E,.O,.E,.E,.O,.E,.E,.o,.e,.P]⟩,
  ⟨false, [.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.o,.o,.e,.e,.P,.E,.O,.E,.E,.O,.E,.O,.P,.E,.O]⟩,
  ⟨false, [.O,.O,.E,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.e,.e,.e,.o,.o,.e,.P,.E,.E,.O,.E,.O,.O,.O,.E,.E,.P]⟩,
  ⟨false, [.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.P,.E,.O,.e,.e,.o,.P,.O,.O,.E,.E,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.P,.E,.E]⟩,
  ⟨true, [.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.P,.E]⟩,
  ⟨false, [.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.P,.O,.O,.E,.O,.E,.O,.O,.E,.O,.E,.E,.E,.E,.o]⟩,
  ⟨true, [.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.P,.e,.e,.P,.E,.O,.O,.E,.E,.O,.O,.O,.O,.O,.E,.E,.o,.e,.o,.o,.o,.o,.e,.e,.P,.E,.O]⟩,
  ⟨true, [.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.E,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.o,.e,.P,.E,.E,.E,.E,.E,.O,.O]⟩,
  ⟨false, [.O,.e,.e,.e,.e,.e,.e,.P,.E,.O,.O,.O,.E,.O,.O,.E,.E,.E,.O,.E,.E]⟩,
  ⟨true, [.O,.O,.O,.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.e,.o,.P,.e,.e,.P,.E,.O,.E,.E,.E,.O]⟩,
  ⟨false, [.O,.O,.O,.E,.O,.O,.e,.e,.e,.e,.e,.e,.o,.e,.e,.o,.e,.o,.o,.e,.e,.P,.E,.O,.E,.E,.O,.E,.O,.P]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.P,.O,.O,.E,.O,.O,.E,.O,.O,.E,.O,.e,.e,.o,.o,.e,.e,.o,.e,.o,.e,.e,.e,.o,.e,.P,.E,.E,.E,.O,.P,.E,.E,.O]⟩,
  ⟨false, [.O,.O,.E,.O,.O,.E,.E]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.P,.O,.O,.E,.O,.O,.E,.O,.E,.E,.E,.E,.o,.o]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.P,.O,.O,.E,.O,.O,.E,.O,.O,.E,.E,.o,.e,.e,.e,.o,.e,.e,.e,.e,.e,.o,.o,.e,.e,.o,.e,.o,.e,.P,.E,.E,.E,.E,.E,.O,.E,.E,.E,.E,.O]⟩,
  ⟨false, [.O,.O,.E,.O,.O,.E,.O,.E]⟩,
  ⟨false, [.O,.O,.O,.E,.O,.E,.O,.e,.e,.o,.e,.e,.o,.e,.o,.e,.P]⟩,
  ⟨false, [.O,.O,.O,.O,.E,.O,.E,.O,.e,.e,.o,.e,.e,.o,.e,.o,.e,.o,.e,.P]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.P,.O,.O,.E,.O,.O,.E,.O,.E,.E,.O,.E,.O,.P]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.P,.O,.O,.E,.O,.O,.E,.O,.O,.O,.E,.E,.P,.E]⟩,
  ⟨false, [.O,.O,.e,.e,.e,.e,.o,.e,.e,.e,.o,.P,.O,.O,.E,.O,.E,.O,.O,.E,.O,.E,.E,.E,.O,.E,.E]⟩,
  ⟨false, [.O,.O,.O,.E,.O,.E,.O,.e,.e,.o,.e,.e,.o,.e,.o,.e,.e,.e,.o,.o,.e,.P,.E,.E,.O,.E,.O,.O,.E,.O,.E,.O,.O,.E,.E,.E]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.P,.O,.O,.E,.O,.O,.E,.O,.E,.E,.E,.O,.e,.e,.o,.e,.e,.o,.o,.e,.o,.o,.e,.P,.E,.E,.O]⟩,
  ⟨false, [.O,.O,.O,.e,.e,.e,.e,.e,.e,.o,.P,.O,.O,.E,.O,.O,.E,.O,.O,.O,.E,.E,.P,.O,.e,.e,.e,.e,.o,.e,.o,.o,.e,.o,.o,.e,.P,.E,.E,.O]⟩
]

/-- The remainder indexes the original 64 words. The quotient gives the
    number of appended even steps, with zero meaning the original word pays. -/
def checkCode (r code : Nat) : Option (Word × Affine) := do
  let w ← words[code%64]?
  let z ← checkWord (origin r) w (code/64)
  some (w,z)

private theorem chain_append {a b c : Nat} (first : Chain a b) (second : Chain b c) :
    Chain a c := by
  induction first with
  | done _ => exact second
  | physical left right _ ih => exact .physical left right (ih second)
  | transfer k _ ih => exact .transfer k (ih second)

private theorem factor_two (x : Nat) (positive : 0 < x) :
    ∃ a c : Nat, c % 2 = 1 ∧ x = 2^a*c := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x % 2 = 1
    · exact ⟨0,x,odd,by simp⟩
    · have halfPositive : 0 < x/2 := by omega
      obtain ⟨a,c,cOdd,factorization⟩ := ih (x/2) (by omega) halfPositive
      refine ⟨a+1,c,cOdd,?_⟩
      have twice : x=2*(x/2) := by omega
      calc
        x=2*(x/2) := twice
        _=2*(2^a*c) := by rw [factorization]
        _=2^(a+1)*c := by rw [Nat.pow_succ]; ac_rfl

private theorem odd_times_power (a c : Nat) (odd : c % 2 = 1) :
    (3^a*c) % 2 = 1 := by
  induction a with
  | zero => simpa using odd
  | succ a ih =>
    rw [Nat.pow_succ, show 3^a*3*c = 3*(3^a*c) by ac_rfl]
    omega

private theorem even_even_tail {x : Nat} (phase : x % 4 = 0) :
    4*orbit x 2 = x := by
  have first := shortcut_even (x:=x) (by omega)
  have last := shortcut_even (x:=shortcut x) (by omega)
  change 4*shortcut (shortcut x) = x
  omega

private theorem even_odd_tail {x : Nat} (phase : x % 4 = 2) :
    4*orbit x 2 = 3*x+2 := by
  have first := shortcut_even (x:=x) (by omega)
  have last := shortcut_odd (x:=shortcut x) (by omega)
  change 4*shortcut (shortcut x) = 3*x+2
  omega

section AlternateStart

set_option maxHeartbeats 850000
set_option maxRecDepth 14000

/-- In the D2 phase the alternate start 2*n+1 is either physically
    coalescent with n, or n coalesces with the smaller start n-1. -/
private theorem alternate_start_of_smaller {n : Nat} (phase : n%4=3)
    (atAlternate : Converges (2*n+1))
    (smaller : ∀ w, 0<w → w<n → Converges w) : Converges n := by
  have quotientPositive : 0 < (n+1)/4 := by omega
  obtain ⟨b,c,cOdd,factorization⟩ := factor_two ((n+1)/4) quotientPositive
  let a := b+2
  let S := 3^a*c
  have entry : n+1 = 2^a*c := by
    dsimp only [a]
    calc
      n+1 = 4*((n+1)/4) := by omega
      _ = 4*(2^b*c) := by rw [factorization]
      _ = 2^(b+2)*c := by
        rw [show b+2=2+b by omega, Nat.pow_add]
        simp only [Nat.reducePow]
        ac_rfl
  have nBook : orbit n a+1 = S := by
    dsimp only [S]
    exact oddRun_endpoint entry
  have sOdd : S%2=1 := by
    dsimp only [S]
    exact odd_times_power a c cOdd
  have alternateEntry : (2*n+1)+1 = 2^(a+1)*c := by
    calc
      (2*n+1)+1 = 2*(n+1) := by omega
      _ = 2*(2^a*c) := by rw [entry]
      _ = (2^a*2)*c := by ac_rfl
      _ = 2^(a+1)*c :=
        congrArg (fun z : Nat => z*c) (Nat.pow_succ 2 a).symm
  have alternateBook : orbit (2*n+1) (a+1)+1 = 3*S := by
    have h := oddRun_endpoint alternateEntry
    dsimp only [S]
    rw [Nat.pow_succ, show 3^a*3*c=3*(3^a*c) by ac_rfl] at h
    exact h
  by_cases sThree : S%4=3
  · have left := even_odd_tail (x:=orbit n a) (by omega)
    have right := even_even_tail (x:=orbit (2*n+1) (a+1)) (by omega)
    have same : orbit (orbit n a) 2 = orbit (orbit (2*n+1) (a+1)) 2 := by
      omega
    apply (converges_shift n a).mp
    apply (converges_shift (orbit n a) 2).mp
    rw [same]
    apply (converges_shift (orbit (2*n+1) (a+1)) 2).mpr
    exact (converges_shift (2*n+1) (a+1)).mpr atAlternate
  · have sOne : S%4=1 := by omega
    let r := b+1
    let U := 3^r*c
    have aEq : a=r+1 := by simp [a,r]
    have sEq : S=3*U := by
      dsimp only [S,U]
      rw [aEq,Nat.pow_succ]
      ac_rfl
    have previousEven := shortcut_even (x:=n-1) (by omega)
    have powerSplit : 2^a*c = 2*(2^r*c) := by
      rw [aEq,Nat.pow_succ]
      ac_rfl
    have previousEntry : shortcut (n-1)+1=2^r*c := by omega
    have previousBook : orbit (shortcut (n-1)) r+1=U := by
      dsimp only [U]
      exact oddRun_endpoint previousEntry
    have uOdd : U%2=1 := by
      dsimp only [U]
      exact odd_times_power r c cOdd
    have uThree : U%4=3 := by omega
    have left := even_even_tail (x:=orbit n a) (by omega)
    have right := even_odd_tail (x:=orbit (shortcut (n-1)) r) (by omega)
    have same : orbit (orbit n a) 2 = orbit (orbit (shortcut (n-1)) r) 2 := by
      omega
    have previous : Converges (n-1) := smaller (n-1) (by omega) (by omega)
    have afterEven : Converges (shortcut (n-1)) := by
      have h := (converges_shift (n-1) 1).mpr previous
      exact h
    have afterRun : Converges (orbit (shortcut (n-1)) r) :=
      (converges_shift (shortcut (n-1)) r).mpr afterEven
    have afterTail : Converges (orbit (orbit (shortcut (n-1)) r) 2) :=
      (converges_shift (orbit (shortcut (n-1)) r) 2).mpr afterRun
    apply (converges_shift n a).mp
    apply (converges_shift (orbit n a) 2).mp
    rw [same]
    exact afterTail

end AlternateStart

private theorem normalize_chain {n raw z : Affine} {halves : Nat}
    (ok : normalize n raw halves = some z) (h : Nat) : Chain (raw.eval h) (z.eval h) := by
  cases halves with
  | zero =>
    have same : raw = z := Option.some.inj ok
    subst z
    exact .done _
  | succ j =>
    by_cases power : raw.base = 2^j*(n.base+1) ∧ raw.slope = 2^j*n.slope
    · exact run_chain (by simpa only [normalize, if_pos power] using ok) h
    · simp [normalize,power] at ok

private theorem checkWord_sound {n z : Affine} {w : Word} {halves : Nat}
    (ok : checkWord n w halves = some z) (h : Nat) :
    Chain ((w.start n).eval h) (z.eval h) ∧ 0 < z.eval h ∧ z.eval h < n.eval h := by
  cases stepWord : run (w.start n) w.moves with
  | none => simp [checkWord,stepWord] at ok
  | some raw =>
    cases stepSuffix : normalize n raw halves with
    | none => simp [checkWord,stepWord,stepSuffix] at ok
    | some finish =>
      by_cases price : 0 < finish.base ∧ finish.base < n.base ∧ finish.slope ≤ n.slope
      · have same : finish = z := Option.some.inj
          (by simpa [checkWord,stepWord,stepSuffix,price] using ok)
        subst z
        have positive : 0 < finish.eval h := by
          unfold Affine.eval
          omega
        exact ⟨chain_append (run_chain stepWord h) (normalize_chain stepSuffix h),
          positive, finish.eval_lt n h price.2.1 price.2.2⟩
      · simp [checkWord,stepWord,stepSuffix,price] at ok

theorem checkCode_sound {r code : Nat} {w : Word} {z : Affine}
    (ok : checkCode r code = some (w,z)) (h : Nat) :
    Chain ((w.start (origin r)).eval h) (z.eval h) ∧
      0 < z.eval h ∧ z.eval h < (origin r).eval h := by
  cases findWord : words[code%64]? with
  | none => simp [checkCode,findWord] at ok
  | some row =>
    cases checked : checkWord (origin r) row (code/64) with
    | none => simp [checkCode,findWord,checked] at ok
    | some finish =>
      have same : (row,finish) = (w,z) := Option.some.inj
        (by simpa [checkCode,findWord,checked] using ok)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact checkWord_sound checked h

private def checkCodes (i : Nat) : List Nat → Bool
  | [] => true
  | code::rest => (checkCode (residue i) code).isSome && checkCodes (i+1) rest

private theorem checkCodes_covered {cs : List Nat} {first i : Nat}
    (check : checkCodes first cs = true) (lower : first ≤ i) (before : i < first+cs.length) :
    ∃ code w z, checkCode (residue i) code = some (w,z) := by
  induction cs generalizing first with
  | nil => simp at before; omega
  | cons code rest ih =>
    simp only [checkCodes, Bool.and_eq_true] at check
    simp only [List.length_cons] at before
    by_cases here : i = first
    · subst i
      cases found : checkCode (residue first) code with
      | none => simp [found] at check
      | some pair => exact ⟨code,pair.1,pair.2,found⟩
    · exact ih check.2 (by omega) (by omega)

private inductive Blocks : Nat → Nat → Type where
  | done (i : Nat) : Blocks i i
  | block {first last : Nat} (codes : List Nat) (size : codes.length = 64)
      (ok : checkCodes first codes = true) (rest : Blocks (first+64) last) : Blocks first last

private theorem Blocks.covered {first last : Nat} (blocks : Blocks first last) (i : Nat) :
    first ≤ i → i < last → ∃ code w z, checkCode (residue i) code = some (w,z) := by
  induction blocks with
  | done _ => intro lower upper; omega
  | @block first last codes size check rest ih =>
    intro lower upper
    by_cases inside : i < first+64
    · exact checkCodes_covered check lower (by rwa [size])
    · exact ih (by omega) upper

/- One candidate code per residue, in increasing order. The generator
   only proposes codes. Each 64-code block is checked by Lean. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private def certificate : Blocks 0 3456 := by
  refine .block [0,6,4,0,2,1,22,5,0,3,24,1,11,4,3,8,0,1,59,0,2,9,6,1,0,3,44,0,2,1,11,52,0,21,4,1,2,7,10,5,0,1,179,0,2,4,3,1,0,16,27,0,2,1,58,5,0,3,7,1,2,334,3,55] (by decide) (by decide) ?_
  refine .block [0,1,11,0,2,8,174,1,0,3,10,0,2,1,3,212,0,358,140,1,11,19,6,5,0,1,30,0,2,9,3,1,0,248,4,0,2,1,11,5,0,3,26,1,2,4,3,9,0,1,23,0,2,15,21,1,0,3,7,0,2,1,3,60] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,334,22,5,0,1,11,0,2,4,3,1,0,35,10,0,2,1,6,5,0,3,140,1,11,16,3,52,0,1,4,0,2,7,141,1,0,3,281,0,2,1,11,234,0,22,169,1,2,24,10,5,0,1,7,0,2,15,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,30,5,0,3,141,1,2,4,3,18,0,1,11,0,2,8,6,1,0,3,10,0,2,1,3,52,0,48,4,1,11,7,289,5,0,1,164,0,2,4,3,1,0,334,23,0,2,1,11,5,0,3,7,1,2,35,3,9] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,15,22,1,0,3,24,0,2,1,3,17,0,9,141,1,2,334,6,5,0,1,11,0,2,23,3,1,0,21,4,0,2,1,53,5,0,3,140,1,11,4,3,8,0,1,30,0,2,9,141,1,0,3,7,0,2,1,11,16] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,17,10,5,0,1,179,0,2,4,3,1,0,242,289,0,2,1,6,5,0,3,141,1,2,334,3,52,0,1,11,0,2,7,287,1,0,3,10,0,2,1,3,212,0,358,23,1,11,16,21,5,0,1,7,0,2,9,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,11,5,0,3,24,1,2,4,3,9,0,1,59,0,2,15,6,1,0,3,290,0,2,1,3,52,0,21,4,1,2,7,167,5,0,1,11,0,2,4,3,1,0,22,10,0,2,1,58,5,0,3,7,1,11,43,3,55] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,9,141,1,0,3,44,0,2,1,11,19,0,358,287,1,2,35,6,5,0,1,182,0,2,15,3,1,0,16,4,0,2,1,53,5,0,3,141,1,2,4,3,18,0,1,11,0,2,8,21,1,0,3,7,0,2,1,3,212] (by decide) (by decide) ?_
  refine .block [0,6,4,1,11,19,22,5,0,1,24,0,2,4,3,1,0,334,305,0,2,1,11,5,0,3,26,1,2,23,3,52,0,1,4,0,2,7,140,1,0,3,289,0,2,1,3,45,0,22,141,1,2,24,44,5,0,1,11,0,2,8,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,190,5,0,3,140,1,11,16,3,8,0,1,29,0,2,9,6,1,0,3,281,0,2,1,11,52,0,8,4,1,2,7,10,5,0,1,179,0,2,4,3,1,0,19,23,0,2,1,21,5,0,3,7,1,2,334,3,18] (by decide) (by decide) ?_
  refine .block [0,1,11,0,2,8,22,1,0,3,24,0,2,1,3,212,0,358,140,1,11,43,6,5,0,1,164,0,2,23,3,1,0,21,4,0,2,1,11,5,0,3,287,1,2,4,3,9,0,1,313,0,2,24,140,1,0,3,7,0,2,1,3,55] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,334,167,5,0,1,11,0,2,4,3,1,0,32,10,0,2,1,6,5,0,3,140,1,11,19,3,52,0,1,4,0,2,7,141,1,0,3,305,0,2,1,11,16,0,358,23,1,2,17,21,5,0,1,7,0,2,15,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,22,5,0,3,24,1,2,4,3,18,0,1,11,0,2,8,6,1,0,3,10,0,2,1,3,52,0,21,4,1,11,16,27,5,0,1,29,0,2,4,3,1,0,22,431,0,2,1,11,5,0,3,7,1,2,32,3,55] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,15,140,1,0,3,290,0,2,1,3,40,0,9,141,1,2,334,6,5,0,1,11,0,2,8,3,1,0,17,4,0,2,1,53,5,0,3,140,1,11,4,3,8,0,1,23,0,2,9,21,1,0,3,7,0,2,1,11,19] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,35,22,5,0,1,24,0,2,4,3,1,0,16,27,0,2,1,6,5,0,3,141,1,2,23,3,52,0,1,11,0,2,7,174,1,0,3,10,0,2,1,3,212,0,22,140,1,11,24,290,5,0,1,7,0,2,9,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,11,5,0,3,26,1,2,4,3,9,0,1,191,0,2,15,6,1,0,3,289,0,2,1,3,52,0,9,4,1,2,7,167,5,0,1,11,0,2,4,3,1,0,35,23,0,2,1,21,5,0,3,7,1,11,16,3,8] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,9,22,1,0,3,24,0,2,1,11,234,0,358,169,1,2,32,6,5,0,1,28,0,2,23,3,1,0,21,4,0,2,1,30,5,0,3,141,1,2,4,3,18,0,1,11,0,2,24,26,1,0,3,7,0,2,1,3,55] (by decide) (by decide) ?_
  refine .block [0,6,4,1,11,43,289,5,0,1,164,0,2,4,3,1,0,334,44,0,2,1,11,5,0,3,287,1,2,35,3,52,0,1,4,0,2,7,140,1,0,3,27,0,2,1,3,17,0,9,23,1,2,334,21,5,0,1,11,0,2,8,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,22,5,0,3,24,1,11,4,3,8,0,1,30,0,2,9,6,1,0,3,305,0,2,1,11,16,0,21,4,1,2,7,10,5,0,1,179,0,2,4,3,1,0,22,289,0,2,1,58,5,0,3,7,1,2,334,3,55] (by decide) (by decide) ?_
  refine .block [0,1,11,0,2,8,287,1,0,3,10,0,2,1,3,212,0,358,140,1,11,16,6,5,0,1,29,0,2,9,3,1,0,248,4,0,2,1,11,5,0,3,169,1,2,4,3,9,0,1,23,0,2,15,21,1,0,3,7,0,2,1,3,40] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,334,22,5,0,1,11,0,2,4,3,1,0,17,10,0,2,1,6,5,0,3,140,1,11,23,3,52,0,1,4,0,2,7,141,1,0,3,44,0,2,1,11,19,0,22,287,1,2,24,10,5,0,1,7,0,2,15,3,1] (by decide) (by decide) ?_
  refine .block [0,16,4,0,2,1,29,5,0,3,141,1,2,4,3,18,0,1,11,0,2,8,6,1,0,3,10,0,2,1,3,52,0,48,4,1,11,7,290,5,0,1,30,0,2,4,3,1,0,334,23,0,2,1,11,5,0,3,7,1,2,17,3,9] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,15,22,1,0,3,24,0,2,1,3,45,0,9,141,1,2,334,6,5,0,1,11,0,2,23,3,1,0,21,4,0,2,1,53,5,0,3,140,1,11,16,3,8,0,1,313,0,2,9,141,1,0,3,7,0,2,1,11,55] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,32,10,5,0,1,179,0,2,4,3,1,0,19,290,0,2,1,6,5,0,3,141,1,2,334,3,52,0,1,11,0,2,7,26,1,0,3,10,0,2,1,3,212,0,358,23,1,11,43,21,5,0,1,7,0,2,9,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,11,5,0,3,24,1,2,4,3,9,0,1,59,0,2,15,6,1,0,3,27,0,2,1,3,52,0,21,4,1,2,7,167,5,0,1,11,0,2,4,3,1,0,22,10,0,2,1,58,5,0,3,7,1,11,19,3,55] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,9,141,1,0,3,305,0,2,1,11,16,0,358,26,1,2,17,6,5,0,1,37,0,2,15,3,1,0,248,4,0,2,1,53,5,0,3,141,1,2,4,3,18,0,1,11,0,2,8,21,1,0,3,7,0,2,1,3,212] (by decide) (by decide) ?_
  refine .block [0,6,4,1,11,16,22,5,0,1,24,0,2,4,3,1,0,334,431,0,2,1,11,5,0,3,169,1,2,23,3,52,0,1,4,0,2,7,140,1,0,3,290,0,2,1,3,40,0,22,141,1,2,24,61,5,0,1,11,0,2,8,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,190,5,0,3,140,1,11,4,3,8,0,1,164,0,2,9,6,1,0,3,44,0,2,1,11,52,0,8,4,1,2,7,10,5,0,1,179,0,2,4,3,1,0,16,23,0,2,1,21,5,0,3,7,1,2,334,3,18] (by decide) (by decide) ?_
  refine .block [0,1,11,0,2,8,22,1,0,3,24,0,2,1,3,212,0,358,140,1,11,19,6,5,0,1,30,0,2,23,3,1,0,21,4,0,2,1,11,5,0,3,26,1,2,4,3,9,0,1,313,0,2,24,140,1,0,3,7,0,2,1,3,55] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,334,167,5,0,1,11,0,2,4,3,1,0,35,10,0,2,1,6,5,0,3,140,1,11,16,3,52,0,1,4,0,2,7,141,1,0,3,281,0,2,1,11,234,0,358,23,1,2,32,21,5,0,1,7,0,2,15,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,22,5,0,3,24,1,2,4,3,18,0,1,11,0,2,8,6,1,0,3,10,0,2,1,3,52,0,21,4,1,11,7,289,5,0,1,164,0,2,4,3,1,0,22,44,0,2,1,11,5,0,3,7,1,2,35,3,55] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,15,140,1,0,3,27,0,2,1,3,17,0,9,141,1,2,334,6,5,0,1,11,0,2,8,3,1,0,248,4,0,2,1,53,5,0,3,140,1,11,4,3,8,0,1,23,0,2,9,21,1,0,3,7,0,2,1,11,16] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,17,22,5,0,1,24,0,2,4,3,1,0,242,289,0,2,1,6,5,0,3,141,1,2,23,3,52,0,1,11,0,2,7,287,1,0,3,10,0,2,1,3,212,0,22,140,1,11,16,27,5,0,1,7,0,2,9,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,11,5,0,3,169,1,2,4,3,9,0,1,191,0,2,15,6,1,0,3,290,0,2,1,3,52,0,9,4,1,2,7,167,5,0,1,11,0,2,4,3,1,0,17,23,0,2,1,21,5,0,3,7,1,11,43,3,8] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,9,22,1,0,3,24,0,2,1,11,19,0,358,287,1,2,35,6,5,0,1,182,0,2,23,3,1,0,16,4,0,2,1,53,5,0,3,141,1,2,4,3,18,0,1,11,0,2,24,174,1,0,3,7,0,2,1,3,55] (by decide) (by decide) ?_
  refine .block [0,6,4,1,11,19,290,5,0,1,30,0,2,4,3,1,0,334,305,0,2,1,11,5,0,3,26,1,2,17,3,52,0,1,4,0,2,7,140,1,0,3,289,0,2,1,3,45,0,9,23,1,2,334,21,5,0,1,11,0,2,8,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,22,5,0,3,24,1,11,16,3,8,0,1,59,0,2,9,6,1,0,3,281,0,2,1,11,52,0,21,4,1,2,7,10,5,0,1,179,0,2,4,3,1,0,22,290,0,2,1,30,5,0,3,7,1,2,334,3,55] (by decide) (by decide) ?_
  refine .block [0,1,11,0,2,8,26,1,0,3,10,0,2,1,3,212,0,358,140,1,11,43,6,5,0,1,164,0,2,9,3,1,0,248,4,0,2,1,11,5,0,3,287,1,2,4,3,9,0,1,23,0,2,15,21,1,0,3,7,0,2,1,3,17] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,334,22,5,0,1,11,0,2,4,3,1,0,32,10,0,2,1,6,5,0,3,140,1,11,23,3,52,0,1,4,0,2,7,141,1,0,3,305,0,2,1,11,16,0,22,26,1,2,24,10,5,0,1,7,0,2,15,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,164,5,0,3,141,1,2,4,3,18,0,1,11,0,2,8,6,1,0,3,10,0,2,1,3,52,0,48,4,1,11,16,27,5,0,1,29,0,2,4,3,1,0,334,23,0,2,1,11,5,0,3,7,1,2,32,3,9] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,15,22,1,0,3,24,0,2,1,3,40,0,9,141,1,2,334,6,5,0,1,11,0,2,23,3,1,0,21,4,0,2,1,53,5,0,3,140,1,11,4,3,8,0,1,313,0,2,9,141,1,0,3,7,0,2,1,11,55] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,35,10,5,0,1,179,0,2,4,3,1,0,16,27,0,2,1,6,5,0,3,141,1,2,334,3,52,0,1,11,0,2,7,174,1,0,3,10,0,2,1,3,212,0,358,23,1,11,19,21,5,0,1,7,0,2,9,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,11,5,0,3,24,1,2,4,3,9,0,1,59,0,2,15,6,1,0,3,289,0,2,1,3,52,0,21,4,1,2,7,167,5,0,1,11,0,2,4,3,1,0,22,10,0,2,1,58,5,0,3,7,1,11,16,3,55] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,9,141,1,0,3,281,0,2,1,11,234,0,358,169,1,2,32,6,5,0,1,28,0,2,15,3,1,0,19,4,0,2,1,30,5,0,3,141,1,2,4,3,18,0,1,11,0,2,8,21,1,0,3,7,0,2,1,3,212] (by decide) (by decide) ?_
  refine .block [0,6,4,1,11,43,22,5,0,1,24,0,2,4,3,1,0,334,44,0,2,1,11,5,0,3,287,1,2,23,3,52,0,1,4,0,2,7,140,1,0,3,27,0,2,1,3,17,0,22,141,1,2,24,431,5,0,1,11,0,2,8,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,190,5,0,3,140,1,11,4,3,8,0,1,30,0,2,9,6,1,0,3,305,0,2,1,11,16,0,8,4,1,2,7,10,5,0,1,179,0,2,4,3,1,0,242,23,0,2,1,21,5,0,3,7,1,2,334,3,18] (by decide) (by decide) ?_
  refine .block [0,1,11,0,2,8,22,1,0,3,24,0,2,1,3,212,0,358,140,1,11,16,6,5,0,1,29,0,2,23,3,1,0,21,4,0,2,1,11,5,0,3,169,1,2,4,3,9,0,1,313,0,2,24,140,1,0,3,7,0,2,1,3,55] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,334,167,5,0,1,11,0,2,4,3,1,0,17,10,0,2,1,6,5,0,3,140,1,11,43,3,52,0,1,4,0,2,7,141,1,0,3,44,0,2,1,11,19,0,358,23,1,2,35,21,5,0,1,7,0,2,15,3,1] (by decide) (by decide) ?_
  refine .block [0,16,4,0,2,1,22,5,0,3,24,1,2,4,3,18,0,1,11,0,2,8,6,1,0,3,10,0,2,1,3,52,0,21,4,1,11,7,290,5,0,1,30,0,2,4,3,1,0,22,305,0,2,1,11,5,0,3,7,1,2,17,3,55] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,15,140,1,0,3,289,0,2,1,3,45,0,9,141,1,2,334,6,5,0,1,11,0,2,8,3,1,0,35,4,0,2,1,53,5,0,3,140,1,11,16,3,8,0,1,23,0,2,9,21,1,0,3,7,0,2,1,11,234] (by decide) (by decide) ?_
  refine .block [0,6,4,1,2,32,22,5,0,1,24,0,2,4,3,1,0,19,290,0,2,1,6,5,0,3,141,1,2,23,3,52,0,1,11,0,2,7,26,1,0,3,10,0,2,1,3,212,0,22,140,1,11,24,289,5,0,1,7,0,2,9,3,1] (by decide) (by decide) ?_
  refine .block [0,6,4,0,2,1,11,5,0,3,287,1,2,4,3,9,0,1,191,0,2,15,6,1,0,3,27,0,2,1,3,52,0,9,4,1,2,7,167,5,0,1,11,0,2,4,3,1,0,32,23,0,2,1,21,5,0,3,7,1,11,19,3,8] (by decide) (by decide) ?_
  refine .block [0,1,4,0,2,9,22,1,0,3,24,0,2,1,11,16,0,358,26,1,2,17,6,5,0,1,37,0,2,23,3,1,0,21,4,0,2,1,53,5,0,3,141,1,2,4,3,18,0,1,11,0,2,24,287,1,0,3,7,0,2,1,3,55] (by decide) (by decide) ?_
  refine .block [0,6,4,1,11,16,27,5,0,1,29,0,2,4,3,1,0,334,431,0,2,1,11,5,0,3,169,1,2,32,3,52,0,1,4,0,2,7,140,1,0,3,290,0,2,1,3,40,0,9,23,1,2,334,21,5,0,1,11,0,2,8,3,1] (by decide) (by decide) ?_
  exact .done _

private theorem residue_index {r : Nat} (bound : r < 20736) (phase : r%4=3)
    (ternary : r%3 ≠ 2) : ∃ i, i < 3456 ∧ residue i = r := by
  have classes : r%12=3 ∨ r%12=7 := by omega
  rcases classes with left | right
  · refine ⟨2*(r/12), by omega, ?_⟩
    simp only [residue, show (2*(r/12))%2=0 by omega, if_pos]
    omega
  · refine ⟨2*(r/12)+1, by omega, ?_⟩
    unfold residue
    rw [if_neg (show (2*(r/12)+1)%2≠0 by omega)]
    omega

theorem catalogue_covered {r : Nat} (bound : r < 20736) (phase : r%4=3)
    (ternary : r%3 ≠ 2) : ∃ code w z, checkCode r code = some (w,z) := by
  obtain ⟨i,inside,atR⟩ := residue_index bound phase ternary
  obtain ⟨code,w,z,check⟩ := certificate.covered i (Nat.zero_le i) inside
  exact ⟨code,w,z,atR ▸ check⟩

theorem catalogue_paid {r : Nat} (bound : r < 20736) (phase : r%4=3)
    (ternary : r%3 ≠ 2) (h : Nat) :
    ∃ (w : Word) (z : Affine), Chain ((w.start (origin r)).eval h) (z.eval h) ∧
      0 < z.eval h ∧ z.eval h < (origin r).eval h := by
  obtain ⟨_,w,z,ok⟩ := catalogue_covered bound phase ternary
  exact ⟨w,z,checkCode_sound ok h⟩

/-- The convergence at the normalized endpoint and, when needed, at n-1
    comes only from the original minimum. -/
theorem residue_excludes_minimal {r : Nat} (bound : r < 20736) (phase : r%4=3)
    (ternary : r%3 ≠ 2) (h : Nat) (restOne : ∀ k, Transfer (3*k+1))
    (smaller : ∀ w, 0 < w → w < (origin r).eval h → Converges w) :
    Converges ((origin r).eval h) := by
  obtain ⟨w,z,route,positive,price⟩ := catalogue_paid bound phase ternary h
  have atStart := route.transport restOne (smaller _ positive price)
  by_cases alternate : w.startsAtM = true
  · have startEq : (w.start (origin r)).eval h = 2*((origin r).eval h)+1 := by
      simp only [Word.start, alternate, if_pos, Affine.eval, Nat.mul_add, ←Nat.mul_assoc]
      omega
    have originPhase : (origin r).eval h%4=3 := by
      simp only [origin, Affine.eval]
      omega
    exact alternate_start_of_smaller originPhase (startEq ▸ atStart) smaller
  · simpa [Word.start, alternate] using atStart

/-- This specific three-P word cannot use its raw endpoint as a paid cut. -/
theorem power_control :
    (checkCode 151 14).isSome = false ∧
    ((checkCode 151 (14+64*5)).map Prod.snd) = some ⟨76,10368⟩ := by decide

end CollatzCharacterBridge.CoberturaD2RestOneTable
