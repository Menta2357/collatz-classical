import R370Columns
namespace R370Multi
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- The acceptor is defined on (d,B) alone. There is no physical test in it.
def accept (s : State) : List Bit → Bool
  | [] => inside s && hit s
  | e::es => inside s && (hit s || accept (child s e.val) es)

theorem reject (s : State) (out : inside s=false) (es : List Bit) :
    accept s es=false := by cases es <;> simp [accept,out]

theorem absorb (es : List Bit) : accept ⟨0,0⟩ es=true := by
  have a : inside ⟨0,0⟩=true := by decide
  have b : hit ⟨0,0⟩=true := by decide
  cases es <;> simp [accept,a,b]

theorem hitChild (s : State) (yes : hit s=true) (e : Bit) : hit (child s e.val)=true := by
  rw [hit,decide_eq_true_eq] at yes
  subst s
  have h : e.val=0 ∨ e.val=1 := by omega
  rcases h with h|h <;> rw [h] <;> decide +kernel

theorem suffix {s : State} {e : Bit} {es : List Bit} (yes : accept s (e::es)=true) :
    accept (child s e.val) es=true := by
  obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp yes
  rcases Bool.or_eq_true_iff.mp h with stop|next
  · have eq := hitChild _ stop e
    rw [hit,decide_eq_true_eq] at eq
    rw [eq]; exact absorb _
  · exact next

namespace Frame
-- While reading the fixed prefix the binary factor is still in the parameter.
def warm (F : Frame) : Nat → Frame
 | 0 => F
 | n+1 => F.advance.warm n

theorem warm_ok {F : Frame} (ok : F.valid) (t : Nat) : (F.warm t).valid := by
  induction t generalizing F with
  | zero => exact ok
  | succ t ih => exact ih (advance_ok ok)

theorem warm_shows {F : Frame} {t v x y l : Nat}
    (h : F.Shows (2^t*v) (iter x l) (iter y l)) :
    (F.warm t).Shows v (iter x (l+t)) (iter y (l+t)) := by
  induction t generalizing F l with
  | zero => simpa [warm] using h
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^t) 2,Nat.mul_assoc] at h
    rw [show l+(t+1)=l+1+t by omega]
    exact ih (F:=F.advance) (l:=l+1) (advance_shows h)

-- The low bits are reconstructed in chronological order, least significant first.
def decode (F : Frame) : List Bit → Nat → Nat
 | [], v => v
 | e::es,v => F.pick e+2*(F.edge e).decode es v

theorem decode_form (F : Frame) (es : List Bit) (v : Nat) :
    F.decode es v=F.decode es 0+2^es.length*v := by
  induction es generalizing F with
  | nil => simp [decode]
  | cons e es ih =>
    rw [decode,ih,decode,List.length_cons,Nat.mul_add,←Nat.add_assoc,Nat.pow_succ]
    ac_rfl

theorem decode_lt (F : Frame) (es : List Bit) : F.decode es 0<2^es.length := by
  induction es generalizing F with
  | nil => change (0:Nat)<1; decide
  | cons e es ih =>
    have := F.pick_lt e
    have := ih (F.edge e)
    rw [decode,List.length_cons,Nat.pow_succ]
    omega

theorem decode_mod (F : Frame) (es : List Bit) (u : Nat) :
    u%2^es.length=F.decode es 0 ↔ ∃ v, u=F.decode es v := by
  constructor
  · intro eq
    refine ⟨u/2^es.length,?_⟩
    rw [decode_form,←eq,Nat.mod_add_div]
  · rintro ⟨v,rfl⟩
    rw [decode_form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (decode_lt _ _)]

theorem decode_injective {F : Frame} (ok : F.valid) {es fs : List Bit}
    (lengths : es.length=fs.length) (eq : F.decode es 0=F.decode fs 0) : es=fs := by
  induction es generalizing F fs with
  | nil => cases fs <;> simp_all
  | cons e es ih =>
    cases fs with
    | nil => simp at lengths
    | cons f fs =>
      rw [decode,decode] at eq
      have he := pick_lt F e
      have hf := pick_lt F f
      have same := pick_unique ok (e:=e) (f:=f) (by omega)
      subst f
      have tail := ih (edge_ok ok e) (fs:=fs) (by simpa using lengths) (by omega)
      rw [tail]

theorem decode_total (F : Frame) (ok : F.valid) (n u : Nat) :
    ∃ es : List Bit, es.length=n ∧ F.decode es 0=u%2^n := by
  induction n generalizing F u with
  | zero => exact ⟨[],rfl,by simp [decode]; omega⟩
  | succ n ih =>
    let e : Bit := ⟨F.lower u%2,by omega⟩
    have parity : u%2=F.pick e := (pick_iff ok e u).mp rfl
    obtain ⟨es,len,form⟩ := ih (F.edge e) (edge_ok ok e) (u/2)
    obtain ⟨v,prev⟩ := ((F.edge e).decode_mod es (u/2)).mp (by rw [len,form])
    refine ⟨e::es,by simp [len],?_⟩
    have H : u=F.decode (e::es) v := by rw [decode,←prev,←parity,Nat.mod_add_div]
    have K := (F.decode_mod (e::es) u).mpr ⟨v,H⟩
    simpa [len] using K.symm

-- A word that hits the normalized diagonal gives actual equality even on
-- arbitrary continuations. Neither coordinate implication is ever inverted.
theorem word_sound (F : Frame) (ok : F.valid) (es : List Bit) (yes : accept F.s es=true)
    {x y t v : Nat} (h : F.Shows (F.decode es v) (iter x t) (iter y t)) :
    iter x (t+es.length)=iter y (t+es.length) := by
  induction es generalizing F t with
  | nil =>
    have eq := (Bool.and_eq_true_iff.mp yes).2
    exact hit_eq ok eq h
  | cons e es ih =>
    have next := suffix yes
    rw [←edge_state ok] at next
    rw [List.length_cons,show t+(es.length+1)=t+1+es.length by omega]
    exact ih (F.edge e) (edge_ok ok e) next (t:=t+1) (edge_shows (e:=e) h)

end Frame
end R370Multi
