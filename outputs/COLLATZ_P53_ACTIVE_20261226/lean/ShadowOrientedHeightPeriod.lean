import ShadowOrientedHeightRun
namespace ShadowOrientedHeightPeriod
open ShadowOrientedHeightRun (cancelOdd)
set_option maxHeartbeats 1500000

structure Book where
  e : Nat
  p : Nat
  b : Nat

def Holds (w : Book) (c d : Nat) : Prop := 2^w.e*d=w.p*c+w.b

def compose (a b : Book) : Book :=
  ⟨a.e+b.e,b.p*a.p,b.p*a.b+2^a.e*b.b⟩

theorem compose_sound {a b : Book} {c v d : Nat}
    (A : Holds a c v) (B : Holds b v d) : Holds (compose a b) c d := by
  unfold Holds at A B ⊢
  simp only [compose,Nat.pow_add]
  calc
    _ = 2^a.e*(2^b.e*d) := by ac_rfl
    _ = b.p*(2^a.e*v)+2^a.e*b.b := by rw [B,Nat.mul_add]; ac_rfl
    _ = _ := by rw [A,Nat.mul_add]; ac_rfl

def book : List Book → Book
  | [] => ⟨0,1,0⟩
  | w::ws => compose w (book ws)

def Exec : List Book → Nat → Nat → Prop
  | [],c,d => c=d
  | w::ws,c,d => ∃ v, Holds w c v ∧ Exec ws v d

theorem book_sound : ∀ ws c d, Exec ws c d → Holds (book ws) c d := by
  intro ws
  induction ws with
  | nil => intro c d h; change c=d at h; subst d; simp [Holds,book]
  | cons w ws ih =>
    intro c d h
    obtain ⟨v,hv,ht⟩ := h
    exact compose_sound hv (ih v d ht)

def Run (w : Book) : Nat → Nat → Nat → Prop
  | 0,c,d => c=d
  | k+1,c,d => ∃ v, Holds w c v ∧ Run w k v d

theorem invariant {e g b c d : Nat} (eq : 2^e*d=(2^e+g)*c+b) :
    2^e*(g*d+b)=(2^e+g)*(g*c+b) := by
  calc
    _ = g*(2^e*d)+2^e*b := by rw [Nat.mul_add]; ac_rfl
    _ = _ := by rw [eq]; simp only [Nat.mul_add,Nat.add_mul]; ac_rfl

theorem payBits {e g b c d k : Nat} (odd : (2^e+g)%2=1)
    (eq : 2^e*d=(2^e+g)*c+b)
    (hd : 2^k ∣ g*d+b) : 2^(e+k) ∣ g*c+b := by
  obtain ⟨z,eqz⟩ := hd
  apply cancelOdd odd
  refine ⟨z,?_⟩
  rw [← invariant eq, eqz,Nat.pow_add,Nat.mul_assoc]

theorem bits {e g b : Nat} (odd : (2^e+g)%2=1) :
    ∀ k c d, Run ⟨e,2^e+g,b⟩ k c d → 2^(e*k) ∣ g*c+b := by
  intro k
  induction k with
  | zero => intro c d h; simp
  | succ k ih =>
    intro c d h
    obtain ⟨v,eq,rest⟩ := h
    have H := payBits odd (show 2^e*v=(2^e+g)*c+b from eq) (ih v d rest)
    rw [Nat.mul_succ,Nat.add_comm]
    exact H

theorem periodBound {w : Book} (grow : 2^w.e≤w.p) (odd : w.p%2=1)
    (pos : 0<w.b) {k c d : Nat} (h : Run w k c d) :
    w.e*k≤((w.p-2^w.e)*c+w.b).log2 := by
  rcases w with ⟨e,p,b⟩
  dsimp at grow odd pos ⊢
  let g := p-2^e
  have P : p=2^e+g := by unfold g; omega
  have H : Run ⟨e,2^e+g,b⟩ k c d := by
    rw [← P]; exact h
  have O : (2^e+g)%2=1 := by rw [← P]; exact odd
  apply (Nat.le_log2 (by omega : g*c+b≠0)).2
  exact Nat.le_of_dvd (by omega) (bits O k c d H)

def Repeat (ws : List Book) : Nat → Nat → Nat → Prop
  | 0,c,d => c=d
  | k+1,c,d => ∃ v, Exec ws c v ∧ Repeat ws k v d

theorem repeatSound (ws : List Book) :
    ∀ k c d, Repeat ws k c d → Run (book ws) k c d := by
  intro k
  induction k with
  | zero => intro c d h; exact h
  | succ k ih =>
    intro c d h
    obtain ⟨v,hv,ht⟩ := h
    exact ⟨v,book_sound ws c v hv,ih v d ht⟩

/-- No positive finite word with an expansive odd affine book can repeat
    forever. Includes changing high-rung modes at fixed heights. -/
theorem noPeriodic (ws : List Book) (ep : 0<(book ws).e)
    (grow : 2^(book ws).e≤(book ws).p)
    (odd : (book ws).p%2=1) (pos : 0<(book ws).b) (c : Nat) :
    ¬∀ k, ∃ d, Repeat ws k c d := by
  intro H
  let L := (((book ws).p-2^(book ws).e)*c+(book ws).b).log2
  obtain ⟨d,r⟩ := H (L+1)
  have T := periodBound grow odd pos (repeatSound ws (L+1) c d r)
  have E := Nat.mul_le_mul_right (L+1) ep
  change (book ws).e*(L+1)≤L at T
  omega
end ShadowOrientedHeightPeriod
