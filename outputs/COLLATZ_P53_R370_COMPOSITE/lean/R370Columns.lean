import R370State

namespace R370Multi
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Frame where
  x : Nat
  y : Nat
  a : Nat
  b : Nat
  s : State
  deriving Repr

namespace Frame
def valid (F : Frame) : Prop :=
  Rel F.s F.x F.y ∧ F.b=3^F.s.d*F.a ∧ F.a%2=1 ∧ Canon F.s

def lower (F : Frame) (v : Nat) := F.x+F.a*v
def upper (F : Frame) (v : Nat) := F.y+F.b*v

theorem affine {F : Frame} (ok : F.valid) (v : Nat) : Rel F.s (F.lower v) (F.upper v) := by
  obtain ⟨eq,b,_⟩ := ok
  unfold Rel at *
  unfold lower upper
  rw [b,Int.natCast_add,Int.natCast_add,eq,Int.natCast_mul,Int.natCast_mul,
    Int.natCast_mul,Int.mul_assoc,Int.mul_add]
  unfold p
  ac_rfl

theorem bothOdd {F : Frame} (ok : F.valid) : F.a%2=1 ∧ F.b%2=1 := by
  refine ⟨ok.2.2.1,?_⟩
  rw [ok.2.1,Nat.mul_mod,odd3,ok.2.2.1]

theorem sorted {F : Frame} (ok : F.valid) : F.a<F.b ∨ (F.a=F.b ∧ F.x≤F.y) := by
  obtain ⟨rel,eq,odd,canon⟩ := ok
  by_cases z : F.s.d=0
  · have := canon z
    unfold Rel at rel
    rw [z,show p 0=1 by rfl] at rel
    rw [z,Nat.pow_zero,Nat.one_mul] at eq
    right; omega
  · have bigger := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1<(3:Nat)) (show 0<F.s.d by omega)) (show 0<F.a by omega)
    rw [Nat.pow_zero,Nat.one_mul,←eq] at bigger
    exact .inl bigger

theorem hitIff {F : Frame} (ok : F.valid) : hit F.s=true ↔ F.a=F.b ∧ F.x=F.y := by
  have rel := ok.1
  unfold Rel at rel
  rw [hit,decide_eq_true_eq]
  constructor
  · intro h
    have d : F.s.d=0 := by rw [h]
    have b : F.s.B=0 := by rw [h]
    have eq := ok.2.1
    rw [d,show p 0=1 by rfl,b] at rel
    rw [d,Nat.pow_zero,Nat.one_mul] at eq
    omega
  · rintro ⟨eq,same⟩
    have pos : 0<F.a := by have := ok.2.2.1; omega
    have d : F.s.d=0 := by
      by_cases d : F.s.d=0
      · exact d
      have bigger := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_right (by decide : 1<(3:Nat)) (show 0<F.s.d by omega)) pos
      rw [Nat.pow_zero,Nat.one_mul,←ok.2.1] at bigger
      omega
    rw [d,show p 0=1 by rfl,same] at rel
    have b : F.s.B=0 := by omega
    change State.mk F.s.d F.s.B = _
    rw [d,b]

def rebase (F : Frame) (v : Nat) : Frame := ⟨F.lower v,F.upper v,F.a,F.b,F.s⟩

theorem rebase_ok {F : Frame} (ok : F.valid) (v : Nat) : (F.rebase v).valid :=
  ⟨affine ok v,ok.2⟩

def advance (F : Frame) : Frame :=
  let e := F.x%2
  let f := F.y%2
  let c := child F.s e
  if flip F.s e then ⟨T F.y,T F.x,3^f*F.b,3^e*F.a,c⟩
  else ⟨T F.x,T F.y,3^e*F.a,3^f*F.b,c⟩

theorem advance_state (F : Frame) : F.advance.s=child F.s (F.x%2) := by
  unfold advance; dsimp only; split <;> rfl

theorem advance_ok {F : Frame} (ok : F.valid) : F.advance.valid := by
  have H := childStep ok.1 ok.2.1
  have odd (x a : Nat) (o : a%2=1) : 3^(x%2)*a%2=1 := by
    rw [Nat.mul_mod,odd3,o]
  dsimp only at H
  unfold advance
  dsimp only
  split
  next sw =>
    rw [if_pos sw] at H
    exact ⟨H.1,H.2,odd _ _ (bothOdd ok).2,childCanonical _ _⟩
  next sw =>
    rw [if_neg sw] at H
    exact ⟨H.1,H.2,odd _ _ (bothOdd ok).1,childCanonical _ _⟩

-- A permutation records the two values, never a reversal of their implication.
def Shows (F : Frame) (v l r : Nat) : Prop :=
  (l=F.lower v ∧ r=F.upper v) ∨ (l=F.upper v ∧ r=F.lower v)

theorem advance_shows {F : Frame} {v l r : Nat} (h : F.Shows (2*v) l r) :
    F.advance.Shows v (T l) (T r) := by
  have col (x a : Nat) :
      T (x+a*(2*v))=T x+3^(x%2)*a*v := by
    rw [show a*(2*v)=2*(a*v) by ac_rfl,stepAffine,Nat.mul_assoc]
  unfold Shows lower upper at *
  unfold advance
  dsimp only
  split <;> dsimp only <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [col]

-- e is a parity of the normalized first arm. It need not be the next bit of w.
def pick (F : Frame) (e : Bit) : Nat := if F.x%2=e.val then 0 else 1
theorem pick_lt (F : Frame) (e : Bit) : F.pick e<2 := by
  unfold pick; split <;> decide

theorem pick_iff {F : Frame} (ok : F.valid) (e : Bit) (v : Nat) :
    F.lower v%2=e.val ↔ v%2=F.pick e := by
  unfold lower pick
  rw [Nat.add_mod,Nat.mul_mod,ok.2.2.1,Nat.one_mul,Nat.mod_mod]
  split <;> omega

theorem pick_unique {F : Frame} (ok : F.valid) {e f : Bit}
    (h : F.pick e=F.pick f) : e=f := by
  have a := (pick_iff ok e (F.pick e)).mpr (Nat.mod_eq_of_lt (pick_lt _ _))
  have b := (pick_iff ok f (F.pick f)).mpr (Nat.mod_eq_of_lt (pick_lt _ _))
  rw [h,b] at a
  exact Fin.ext a.symm

def edge (F : Frame) (e : Bit) : Frame := (F.rebase (F.pick e)).advance

theorem edge_ok {F : Frame} (ok : F.valid) (e : Bit) : (F.edge e).valid :=
  advance_ok (rebase_ok ok _)

theorem edge_state {F : Frame} (ok : F.valid) (e : Bit) :
    (F.edge e).s=child F.s e.val := by
  rw [edge,advance_state]
  change child F.s (F.lower (F.pick e)%2)=_
  rw [(pick_iff ok e _).mpr (Nat.mod_eq_of_lt (pick_lt _ _))]

theorem edge_shows {F : Frame} {e : Bit} {v l r : Nat}
    (h : F.Shows (F.pick e + 2*v) l r) : (F.edge e).Shows v (T l) (T r) := by
  apply advance_shows
  simp only [Shows,lower,upper,rebase,Nat.mul_add,←Nat.add_assoc] at h ⊢
  exact h

theorem hit_eq {F : Frame} (ok : F.valid) (yes : hit F.s=true)
    {v l r : Nat} (h : F.Shows v l r) : l=r := by
  obtain ⟨a,x⟩ := (hitIff ok).mp yes
  unfold Shows lower upper at h
  rw [a,x] at h
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> exact l.trans r.symm

end Frame
end R370Multi
