import R370CycleIteration
import R370MultistateTransfer

namespace R370UnboundedIndex
open R370Multi
open R370MeetingRoute (run)
open R370CycleIteration (initial failWord)
open R370FiniteWalk (Word)
open CollatzCharacterBridge.CoberturaInverted

def bit (e : Bool) : Bit := ⟨e.toNat,by cases e <;> decide⟩
def bits (w : Word) : List Bit := w.map bit

theorem bits_length (w : Word) : (bits w).length=w.length := by simp [bits]
theorem bits_injective {w v : Word} (h : bits w=bits v) : w=v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all [bits]
  | cons b w ih =>
    cases v with
    | nil => simp [bits] at h
    | cons c v =>
      have h' : bit b=bit c ∧ bits w=bits v := by simpa [bits] using h
      have bc : b=c := by
        cases b <;> cases c <;> simp_all [bit]
      rw [bc,ih h'.2]

def root : Frame := (init 0).warm 39

theorem root_valid : root.valid := Frame.warm_ok (init_ok 0) 39

theorem root_state : root.s=initial.q := by decide +kernel

theorem root_shows (w : Nat) :
    root.Shows w (iter (3*j w+2) 39) (iter (27*j w+20) 39) := by
  apply Frame.warm_shows (t:=39) (l:=0)
  left
  change 3*j w+2=3*j 0+2+3^14*(2^39*w) ∧
    27*j w+20=27*j 0+20+3^16*(2^39*w)
  unfold j
  constructor <;> omega

theorem unbounded_word_sound (F : Frame) (ok : F.valid) (w : Word)
    (yes : run F.s w=⟨0,0⟩)
    {x y t v : Nat} (h : F.Shows (F.decode (bits w) v) (iter x t) (iter y t)) :
    iter x (t+w.length)=iter y (t+w.length) := by
  induction w generalizing F t with
  | nil =>
    have hh : hit F.s=true := by
      change F.s=⟨0,0⟩ at yes
      rw [yes]; decide
    simpa [bits,Frame.decode] using Frame.hit_eq ok hh h
  | cons e w ih =>
    have ss := Frame.edge_state ok (bit e)
    have hyes : run (F.edge (bit e)).s w=⟨0,0⟩ := by
      rw [ss]
      exact yes
    have hh : (F.edge (bit e)).Shows ((F.edge (bit e)).decode (bits w) v)
        (iter x (t+1)) (iter y (t+1)) := by
      exact Frame.edge_shows (e:=bit e) h
    rw [List.length_cons,show t+(w.length+1)=t+1+w.length by omega]
    exact ih _ (Frame.edge_ok ok _) hyes hh

def paramW (w : Word) (v : Nat) : Nat := root.decode (bits w) v

theorem param_form (w : Word) (v : Nat) :
    paramW w v=paramW w 0+2^w.length*v := by
  unfold paramW; rw [Frame.decode_form,bits_length]

theorem param_lt (w : Word) : paramW w 0<2^w.length := by
  unfold paramW; simpa [bits_length] using Frame.decode_lt root (bits w)

theorem param_injective {w v : Word} (hlen : w.length=v.length)
    (he : paramW w 0=paramW v 0) : w=v := by
  apply bits_injective
  exact Frame.decode_injective root_valid (by simpa [bits_length] using hlen) he

theorem bits_surjective (es : List Bit) : ∃ w : Word,bits w=es := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨w,hw⟩ := ih
    have h : e.val=0 ∨ e.val=1 := by omega
    rcases h with h|h
    · refine ⟨false::w,?_⟩
      change bit false :: bits w=e::es
      rw [hw,show bit false=e by apply Fin.ext; exact h.symm]
    · refine ⟨true::w,?_⟩
      change bit true :: bits w=e::es
      rw [hw,show bit true=e by apply Fin.ext; exact h.symm]

theorem param_total (n u : Nat) :
    ∃ w : Word,w.length=n ∧ paramW w 0=u%2^n := by
  obtain ⟨es,hl,he⟩ := Frame.decode_total root root_valid n u
  obtain ⟨w,hw⟩ := bits_surjective es
  refine ⟨w,?_,?_⟩
  · rw [←hw,bits_length] at hl; exact hl
  · unfold paramW; rw [hw,he]

theorem meet_on_cylinder (w : Word) (v : Nat)
    (yes : run initial.q w=⟨0,0⟩) :
    iter (3*j (paramW w v)+2) (39+w.length)=
      iter (27*j (paramW w v)+20) (39+w.length) := by
  apply unbounded_word_sound root root_valid w
  · rw [root_state]; exact yes
  · exact root_shows _

theorem transfer_on_cylinder (w : Word) (v : Nat)
    (yes : run initial.q w=⟨0,0⟩) :
    Transfer (j (paramW w v)) := by
  intro hx
  have hm := meet_on_cylinder w v yes
  rw [iter_eq,iter_eq] at hm
  have conv := (converges_shift (X (j (paramW w v))) (39+w.length)).mpr hx
  rw [show X (j (paramW w v))=3*j (paramW w v)+2 by rfl,hm] at conv
  exact (converges_shift (Y (j (paramW w v))) (39+w.length)).mp conv

end R370UnboundedIndex
