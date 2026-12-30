import R370Starts
import Phase85UnweightedCore

namespace R370Multi
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)

theorem iter_eq (x n : Nat) : iter x n=orbit x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,ih,orbit_add]
    rfl

theorem physical {r w : Nat} {es : List Bit} (h : Admits r es w) :
    orbit (X (j w)) (47+es.length)=orbit (Y (j w)) (47+es.length) := by
  rw [←iter_eq,←iter_eq]
  exact word_meets h

-- Transfer is used only here, after the physical arms have been identified.
theorem transfer {r w : Nat} {es : List Bit} (h : Admits r es w) : Transfer (j w) := by
  intro hx
  have conv := (converges_shift (X (j w)) (47+es.length)).mpr hx
  rw [physical h] at conv
  exact (converges_shift (Y (j w)) (47+es.length)).mp conv

theorem accepted_transfer (r : Nat) (es : List Bit) (hr : Allowed r)
    (yes : accept (start r).s es=true) (v : Nat) :
    Transfer (j (r+256*((start r).decode es 0+2^es.length*v))) := by
  rw [←Frame.decode_form]
  exact transfer (r:=r) (es:=es) ⟨hr,yes,(class_iff r hr es _).mpr ⟨v,rfl⟩⟩

theorem accepted_index (i : Nat)
    (guard : ∃ r es w, i=j w ∧ Admits r es w) : Transfer i := by
  obtain ⟨r,es,w,rfl,h⟩ := guard
  exact transfer h

theorem sample_transfer (v : Nat) :
    Transfer (107221799868271297560453+876488338465357824*2^18*v) := by
  have E : 107221799868271297560453+876488338465357824*2^18*v=j (122178+2^18*v) := by
    unfold j; omega
  rw [E]
  exact transfer (sample_class v)

end R370Multi
