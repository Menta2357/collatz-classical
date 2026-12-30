import R370RenewalScalar

namespace R370PrefixTree
open R370FiniteWalk (Word words word_count)
open R370OccupationBridge (totalRat rat_branches)

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
open Tree

def height : Tree α → Nat
  | leaf _ => 0
  | fork a b => 1+max (height a) (height b)

def bind (t : Tree α) (f : α→Tree β) : Tree β :=
  match t with
  | leaf x => f x
  | fork a b => fork (bind a f) (bind b f)

def expect (t : Tree α) (f : α→ℚ) : ℚ :=
  match t with
  | leaf x => f x
  | fork a b => (expect a f+expect b f)/2

-- The unread suffix is returned, never discarded or redrawn.
def eval (default : α) : Tree α → Word → α × Word
  | leaf x,w => (x,w)
  | fork _ _,[] => (default,[])
  | fork a b,e::w => eval default (if e then b else a) w

theorem height_bind (t : Tree α) (f : α→Tree β) (B : Nat)
    (h : ∀x,height (f x)≤B) : height (bind t f)≤height t+B := by
  induction t with
  | leaf x => simpa [bind,height] using h x
  | fork a b ha hb =>
    simp only [bind,height]
    have h1 : height (bind a f)≤max (height a) (height b)+B := by
      exact ha.trans (Nat.add_le_add_right (Nat.le_max_left _ _) _)
    have h2 : height (bind b f)≤max (height a) (height b)+B := by
      exact hb.trans (Nat.add_le_add_right (Nat.le_max_right _ _) _)
    omega

theorem expect_bind (t : Tree α) (f : α→Tree β) (g : β→ℚ) :
    expect (bind t f) g=expect t (fun x=>expect (f x) g) := by
  induction t with
  | leaf x => rfl
  | fork a b ha hb => simp only [bind,expect,ha,hb]

theorem expect_mono (t : Tree α) (f g : α→ℚ) (h : ∀x,f x≤g x) :
    expect t f≤expect t g := by
  induction t with
  | leaf x => exact h x
  | fork a b ha hb => simp only [expect]; linarith

theorem expect_const (t : Tree α) (c : ℚ) :
    expect t (fun _=>c)=c := by
  induction t with
  | leaf x => rfl
  | fork a b ha hb => simp only [expect,ha,hb]; ring

theorem expect_add (t : Tree α) (f g : α→ℚ) :
    expect t (fun x=>f x+g x)=expect t f+expect t g := by
  induction t with
  | leaf x => rfl
  | fork a b ha hb => simp only [expect,ha,hb]; ring

theorem expect_scale (t : Tree α) (f : α→ℚ) (c : ℚ) :
    expect t (fun x=>c*f x)=c*expect t f := by
  induction t with
  | leaf x => rfl
  | fork a b ha hb => simp only [expect,ha,hb]; ring

theorem eval_bind (da : α) (db : β) (t : Tree α) (f : α→Tree β)
    (w : Word) (h : height t≤w.length) :
    eval db (bind t f) w=eval db (f (eval da t w).1) (eval da t w).2 := by
  induction t generalizing w with
  | leaf x => cases w <;> rfl
  | fork a b ha hb =>
    cases w with
    | nil => simp [height] at h
    | cons e w =>
      have h' : max (height a) (height b)≤w.length := by simp [height] at h; omega
      cases e
      · simp only [bind,eval,Bool.false_eq_true,if_false]
        exact ha _ ((Nat.le_max_left _ _).trans h')
      · simp only [bind,eval,if_true]
        exact hb _ ((Nat.le_max_right _ _).trans h')

theorem total_const_rat (n : Nat) (c : ℚ) :
    totalRat n (fun _=>c)=(2:ℚ)^n*c := by
  change ((words n).map (Function.const Word c)).sum=_
  rw [List.map_const,List.sum_replicate,word_count]
  ring

theorem expect_words (d : α) (t : Tree α) (f : α→ℚ) (n : Nat)
    (h : height t≤n) :
    totalRat n (fun w=>f (eval d t w).1)=(2:ℚ)^n*expect t f := by
  induction t generalizing n with
  | leaf x =>
    have he (w : Word) : (eval d (leaf x) w).1=x := by cases w <;> rfl
    simp_rw [he]
    exact total_const_rat n (f x)
  | fork a b ha hb =>
    cases n with
    | zero => simp [height] at h
    | succ n =>
      have h' : max (height a) (height b)≤n := by simp [height] at h; omega
      rw [rat_branches]
      simp only [eval,Bool.false_eq_true,if_false,if_true]
      rw [ha _ ((Nat.le_max_left _ _).trans h'),hb _ ((Nat.le_max_right _ _).trans h')]
      simp only [expect,pow_succ]
      ring

end R370PrefixTree
