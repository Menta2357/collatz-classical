import R370PrefixTree

namespace R370PhysicalPrefix
open R370Multi (State child Canon childCanonical)
open R370PrefixTree (height eval expect bind)
open R370PrefixTree.Tree
open R370PotentialDrift
open R370UnboundedExcursion (E0 step0 qstep0 finish0)
open R370FiniteWalk (Word words total)
open R370MeetingRoute (run)

structure Payload where
  q : State
  Q : ℚ

def Valid (p : Payload) : Prop :=
  Canon p.q ∧ 0≤p.Q ∧ potentialSq p.q≤p.Q^2

def adv (p : Payload) (e : Bool) : Payload :=
  ⟨child p.q e.toNat,renewQ p.q e.toNat p.Q⟩

theorem adv_valid (p : Payload) (e : Bool) (hp : Valid p) : Valid (adv p e) := by
  exact ⟨childCanonical _ _,cert_renew _ _ (by cases e <;> decide) _ hp.2.1 hp.2.2⟩

def All (P : α→Prop) : R370PrefixTree.Tree α→Prop
  | leaf x => P x
  | fork a b => All P a ∧ All P b

theorem all_expect_le (P : α→Prop) (t : R370PrefixTree.Tree α) (f g : α→ℚ)
    (ht : All P t) (h : ∀x,P x→f x≤g x) :
    expect t f≤expect t g := by
  induction t with
  | leaf x => exact h x ht
  | fork a b ha hb =>
    have h1 := ha ht.1
    have h2 := hb ht.2
    simp only [expect]; linarith

theorem all_bind (P : α→Prop) (S : β→Prop) (t : R370PrefixTree.Tree α) (f : α→R370PrefixTree.Tree β)
    (ht : All P t) (h : ∀x,P x→All S (f x)) :
    All S (bind t f) := by
  induction t with
  | leaf x => exact h x ht
  | fork a b ha hb => exact ⟨ha ht.1,hb ht.2⟩

-- A tree realizes the physical dynamics at every consumed bit.
def Realizes (get : α→State) : R370PrefixTree.Tree α → State → Prop
  | leaf x,q => get x=q
  | fork a b,q => Realizes get a (child q 0) ∧ Realizes get b (child q 1)

theorem realizes_bind (get : α→State) (get' : β→State) (t : R370PrefixTree.Tree α)
    (f : α→R370PrefixTree.Tree β) (q : State) (ht : Realizes get t q)
    (h : ∀x,Realizes get' (f x) (get x)) :
    Realizes get' (bind t f) q := by
  induction t generalizing q with
  | leaf x => exact ht ▸ h x
  | fork a b ha hb => exact ⟨ha _ ht.1,hb _ ht.2⟩

theorem realizes_eval (get : α→State) (t : R370PrefixTree.Tree α) (q : State) (default : α)
    (w : Word) (ht : Realizes get t q) (hl : height t≤w.length) :
    ∃ u : Word, w=u++(eval default t w).2 ∧ run q u=get (eval default t w).1 := by
  induction t generalizing q w with
  | leaf x =>
    cases w <;> exact ⟨[],rfl,ht.symm⟩
  | fork a b ha hb =>
    cases w with
    | nil => simp [height] at hl
    | cons e w =>
      have hh : max (height a) (height b)≤w.length := by simp [height] at hl; omega
      cases e
      · obtain ⟨u,hu,hr⟩ := ha _ _ ht.1 ((Nat.le_max_left _ _).trans hh)
        refine ⟨false::u,?_,?_⟩
        · simp only [eval,Bool.false_eq_true,if_false,List.cons_append]
          rw [←hu]
        · simpa only [eval,Bool.false_eq_true,if_false,run,Bool.toNat_false] using hr
      · obtain ⟨u,hu,hr⟩ := hb _ _ ht.2 ((Nat.le_max_right _ _).trans hh)
        refine ⟨true::u,?_,?_⟩
        · simp only [eval,if_true,List.cons_append]
          rw [←hu]
        · simpa only [eval,if_true,run,Bool.toNat_true] using hr

def excTree : Nat→Payload→R370PrefixTree.Tree Payload
  | 0,p => leaf p
  | n+1,p => if p.q.d=0 then leaf p
      else fork (excTree n (adv p false)) (excTree n (adv p true))

def fullTree : Nat→Payload→R370PrefixTree.Tree Payload
  | 0,p => leaf p
  | n+1,p => fork (fullTree n (adv p false)) (fullTree n (adv p true))

theorem exc_height (n : Nat) (p : Payload) : height (excTree n p)≤n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [excTree]; split
    · simp [height]
    · simp only [height]; have h0 := ih (adv p false); have h1 := ih (adv p true); omega

theorem full_height (n : Nat) (p : Payload) : height (fullTree n p)=n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [fullTree,height,ih,Nat.add_comm]

theorem exc_valid (n : Nat) (p : Payload) (hp : Valid p) : All Valid (excTree n p) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    rw [excTree]; split
    · exact hp
    · exact ⟨ih _ (adv_valid _ _ hp),ih _ (adv_valid _ _ hp)⟩

theorem full_valid (n : Nat) (p : Payload) (hp : Valid p) : All Valid (fullTree n p) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih => exact ⟨ih _ (adv_valid _ _ hp),ih _ (adv_valid _ _ hp)⟩

theorem exc_realizes (n : Nat) (p : Payload) : Realizes Payload.q (excTree n p) p.q := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [excTree]; split
    · rfl
    · exact ⟨ih (adv p false),ih (adv p true)⟩

theorem full_realizes (n : Nat) (p : Payload) : Realizes Payload.q (fullTree n p) p.q := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ⟨ih (adv p false),ih (adv p true)⟩

theorem E0_stop (n : Nat) (s : State) (Q : ℚ) (hd : s.d=0) :
    E0 n s Q=Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [E0,step0,qstep0,hd,ih]

theorem exc_Q (n : Nat) (p : Payload) : expect (excTree n p) Payload.Q=E0 n p.q p.Q := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [excTree]; split
    · rename_i h; rw [expect,E0_stop _ _ _ h]
    · rename_i h
      rw [expect,ih,ih,E0]
      simp [adv,step0,qstep0,show 0<p.q.d by omega]

theorem full_Q_bound (n : Nat) (p : Payload) (hp : Valid p) :
    expect (fullTree n p) Payload.Q≤p.Q+(n:ℚ) := by
  induction n generalizing p with
  | zero => simp [fullTree,expect]
  | succ n ih =>
    have h0 := ih (adv p false) (adv_valid _ _ hp)
    have h1 := ih (adv p true) (adv_valid _ _ hp)
    have hm := mean_renew p.q p.Q hp.2.1
    have hw : weight p.q≤1 := by
      unfold weight
      exact pow_le_one₀ (by norm_num [R370RationalMajorant.r]) (by norm_num [R370RationalMajorant.r])
    simp only [adv,Bool.toNat_false,Bool.toNat_true] at h0 h1
    simp only [fullTree,expect,adv,Bool.toNat_false,Bool.toNat_true]
    have hq := hp.2.1
    push_cast
    linarith

theorem full_eval_state (n : Nat) (p d : Payload) (w : Word) (hl : w.length=n) :
    (eval d (fullTree n p) w).1.q=run p.q w := by
  induction n generalizing p w with
  | zero =>
    have hw : w=[] := List.length_eq_zero_iff.mp hl
    subst w; rfl
  | succ n ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      have hw : w.length=n := by simpa using hl
      cases b
      · simp only [fullTree,eval,Bool.false_eq_true,if_false,run,Bool.toNat_false]
        exact ih (adv p false) w hw
      · simp only [fullTree,eval,if_true,run,Bool.toNat_true]
        exact ih (adv p true) w hw

theorem finish0_stop (s : State) (w : Word) (hd : s.d=0) :
    finish0 s w=s := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [finish0,step0,hd,ih]

theorem exc_eval_state (n : Nat) (p d : Payload) (w : Word) (hl : w.length=n) :
    (eval d (excTree n p) w).1.q=finish0 p.q w := by
  induction n generalizing p w with
  | zero =>
    have hw : w=[] := List.length_eq_zero_iff.mp hl
    subst w; rfl
  | succ n ih =>
    rw [excTree]
    by_cases h : p.q.d=0
    · rw [if_pos h,finish0_stop _ _ h]
      cases w <;> rfl
    · rw [if_neg h]
      have hp : 0<p.q.d := by omega
      cases w with
      | nil => simp at hl
      | cons b w =>
        have hw : w.length=n := by simpa using hl
        cases b
        · simp only [eval,Bool.false_eq_true,if_false,finish0,step0,if_pos hp,Bool.toNat_false]
          exact ih (adv p false) w hw
        · simp only [eval,if_true,finish0,step0,if_pos hp,Bool.toNat_true]
          exact ih (adv p true) w hw

end R370PhysicalPrefix
