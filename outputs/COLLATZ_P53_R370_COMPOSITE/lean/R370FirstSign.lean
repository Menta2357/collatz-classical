import R370State
import R370FiniteWalk

/-! First change of a positive height, on complete finite words of the parity e.
    The offset is signed. No test on the suffix follows the first disagreement. -/
namespace R370FirstSign
open R370Multi (State child second normalize)
open R370FiniteWalk (Word words)

-- For positive height the negative-slope-order branch cannot be selected.
-- Normalization at height zero can negate the offset, but keeps height zero.
theorem height_formula (s : State) (e : Nat) (hd : 0<s.d) (he : e<2) :
    second s e = (((e:Int)+s.B)%2).toNat ∧
    (child s e).d = s.d + second s e - e := by
  constructor
  · rw [second, Int.add_comm]
  · unfold child
    dsimp only
    rw [if_neg (by omega)]
    unfold normalize
    split <;> simp only <;> omega

theorem sign_rule (s : State) (e : Nat) (hd : 0<s.d) (he : e<2) :
    (second s e = e ↔ s.B%2=0) ∧
    (child s e).d = if s.B%2=0 then s.d else if e=0 then s.d+1 else s.d-1 := by
  rw [(height_formula s e hd he).2]
  unfold second
  constructor
  · omega
  · split <;> first | omega | split <;> omega

-- false = parity zero = upward, true = parity one = downward.
def advance (s : State) (e : Bool) : State := child s e.toNat
def target (d : Nat) (b : Bool) : Nat := if b then d-1 else d+1

theorem height_bit (s : State) (e : Bool) (hd : 0<s.d) :
    (advance s e).d = if s.B%2=0 then s.d else target s.d e := by
  unfold advance
  rw [(sign_rule s e.toNat hd (by cases e <;> decide)).2]
  cases e <;> rfl

theorem same_iff (s : State) (e : Bool) (hd : 0<s.d) :
    (advance s e).d = s.d ↔ s.B%2=0 := by
  rw [height_bit s e hd]
  cases e <;> simp only [target, Bool.false_eq_true, if_false, if_true] <;> split <;> omega

theorem change_iff (s : State) (e b : Bool) (hd : 0<s.d) :
    (advance s e).d = target s.d b ↔ s.B%2=1 ∧ e=b := by
  rw [height_bit s e hd]
  cases e <;> cases b <;> simp [target] <;> first | omega | split <;> omega

def run (s : State) : Word → State
  | [] => s
  | e::w => run (advance s e) w

def Flat (s : State) (p : Word) : Prop :=
  ∀ t, t≤p.length → (run s (p.take t)).d = s.d

-- The bit at the first change is at zero-based index p.length.
-- The definition only observes heights and does not test the current offset.
def FirstChange (s : State) (w : Word) (b : Bool) : Prop :=
  ∃ (p : Word) (e : Bool) (q : Word), w=p++e::q ∧ Flat s p ∧
    (advance (run s p) e).d = target s.d b

-- The decision to stop uses the parent state, before consuming e.
def first (s : State) : Word → Option Bool
  | [] => none
  | e::w => if s.B%2=0 then first (advance s e) w else some e

def mate (s : State) : Word → Word
  | [] => []
  | e::w => if s.B%2=0 then e :: mate (advance s e) w else (!e)::w

private theorem flat_cons (s : State) (e : Bool) (w : Word) :
    Flat s (e::w) ↔ (advance s e).d = s.d ∧ Flat (advance s e) w := by
  constructor
  · intro h
    have d : (advance s e).d=s.d := h 1 (by simp)
    refine ⟨d, ?_⟩
    intro t ht
    rw [d]
    exact h (t+1) (by simp [ht])
  · rintro ⟨d,tail⟩ t ht
    cases t with
    | zero => rfl
    | succ t =>
      exact (tail t (by simpa using ht)).trans d

theorem none_iff (s : State) (w : Word) (hd : 0<s.d) :
    first s w = none ↔ Flat s w := by
  induction w generalizing s with
  | nil => simp [first, Flat, run]
  | cons e w ih =>
    rw [first, flat_cons, same_iff s e hd]
    by_cases h : s.B%2=0
    · have d := (same_iff s e hd).mpr h
      rw [if_pos h, ih _ (by omega), and_iff_right h]
    · simp [h]

private theorem split_first (s : State) (w : Word) (b : Bool) (hit : first s w = some b) :
    ∃ p q : Word, w=p++b::q ∧ first s p=none ∧ (run s p).B%2=1 := by
  induction w generalizing s with
  | nil => simp [first] at hit
  | cons e w ih =>
    rw [first] at hit
    split at hit
    next even =>
      obtain ⟨p,q,rfl,no,odd⟩ := ih _ hit
      exact ⟨e::p,q,rfl,by rw [first,if_pos even,no],odd⟩
    next off =>
      have eq := Option.some.inj hit
      subst e
      exact ⟨[],w,rfl,rfl,by simp only [run]; omega⟩

-- For every suffix the same prefix determines the stop and both signs.
theorem at_prefix (s : State) (p q : Word) (b : Bool) (no : first s p=none)
    (odd : (run s p).B%2=1) :
    first s (p++b::q)=some b ∧ mate s (p++b::q)=p++(!b)::q := by
  induction p generalizing s with
  | nil =>
    rw [run] at odd
    simp [first, mate, odd]
  | cons e p ih =>
    rw [first] at no
    split at no
    next even =>
      obtain ⟨h,m⟩ := ih _ no odd
      simp only [List.cons_append, first, mate, if_pos even, h, m, and_self]
    next => contradiction

theorem first_iff (s : State) (w : Word) (b : Bool) (hd : 0<s.d) :
    first s w = some b ↔ FirstChange s w b := by
  constructor
  · intro hit
    obtain ⟨p,q,rfl,no,odd⟩ := split_first s w b hit
    have flat := (none_iff s p hd).mp no
    have d := flat p.length (Nat.le_refl _)
    rw [List.take_length] at d
    refine ⟨p,b,q,rfl,flat,?_⟩
    rw [←d, change_iff _ _ _ (by omega)]
    exact ⟨odd,rfl⟩
  · rintro ⟨p,e,q,rfl,flat,jump⟩
    have d := flat p.length (Nat.le_refl _)
    rw [List.take_length] at d
    rw [←d, change_iff _ _ _ (by omega)] at jump
    obtain ⟨odd,rfl⟩ := jump
    exact (at_prefix s p q e ((none_iff s p hd).mpr flat) odd).1

theorem mate_involution (s : State) (w : Word) : mate s (mate s w) = w := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    by_cases h : s.B%2=0 <;> simp [mate, h, ih]

theorem mate_length (s : State) (w : Word) : (mate s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    by_cases h : s.B%2=0 <;> simp [mate, h, ih]

theorem mate_waits (s : State) (w : Word) (no : first s w=none) : mate s w=w := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
    rw [first] at no
    split at no
    next even => rw [mate,if_pos even,ih _ no]
    next => contradiction

theorem pairing (s : State) (w : Word) (b : Bool) (hd : 0<s.d) (hit : FirstChange s w b) :
    FirstChange s (mate s w) (!b) ∧
    ∃ p q : Word, p.length < w.length ∧ Flat s p ∧ (run s p).B%2=1 ∧
      w=p++b::q ∧ mate s w=p++(!b)::q := by
  obtain ⟨p,q,rfl,no,odd⟩ := split_first s w b ((first_iff s w b hd).mpr hit)
  have sw := (at_prefix s p q b no odd).2
  refine ⟨?_,p,q,by simp,(none_iff s p hd).mp no,odd,rfl,sw⟩
  rw [sw, ← first_iff s _ _ hd]
  exact (at_prefix s p q (!b) no odd).1

-- The sealed enumeration counts every full word once, including all unused suffixes.
def count (s : State) (n : Nat) (b : Bool) : Nat :=
  (words n).countP (fun w => decide (first s w = some b))

theorem exact_count (s : State) (n : Nat) : count s n false = count s n true := by
  induction n generalizing s with
  | zero => simp [count, words, first]
  | succ n ih =>
    by_cases even : s.B%2=0
    · have branch (b : Bool) : count s (n+1) b =
          count (advance s false) n b + count (advance s true) n b := by
        unfold count
        rw [words, List.countP_append, List.countP_map, List.countP_map]
        simp only [Function.comp_def, first, if_pos even]
      rw [branch, branch, ih, ih]
    · simp [count, words, List.countP_append, List.countP_map, Function.comp_def, first, even]

-- Count the actual first height change using the proven decision procedure.
def changes (s : State) (hd : 0<s.d) (b : Bool) (w : Word) : Bool :=
  @decide (FirstChange s w b) (decidable_of_iff (first s w = some b) (first_iff s w b hd))

theorem changes_iff (s : State) (hd : 0<s.d) (b : Bool) (w : Word) :
    changes s hd b w = true ↔ FirstChange s w b := by
  letI : Decidable (FirstChange s w b) :=
    decidable_of_iff (first s w = some b) (first_iff s w b hd)
  change decide (FirstChange s w b) = true ↔ FirstChange s w b
  rw [decide_eq_true_eq]

theorem equal_signs (s : State) (n : Nat) (hd : 0<s.d) :
    (words n).countP (changes s hd false) = (words n).countP (changes s hd true) := by
  have eq (b : Bool) : (words n).countP (changes s hd b) = count s n b := by
    apply List.countP_congr
    intro w _
    simp only [changes_iff, decide_eq_true_eq, first_iff s _ _ hd]
  rw [eq,eq,exact_count]

end R370FirstSign
