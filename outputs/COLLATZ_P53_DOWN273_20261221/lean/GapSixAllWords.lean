import GapSixTwoBranches
import DyadicSelector

namespace GapSixAllWords
open GapSixTwoBranches

def modulus (w : List Bool) : Nat := 2^(8+5*w.length)

inductive Trail : List Bool → Nat → Nat → Prop
 | stop (s : Nat) : Trail [] s s
 | step28 (w : List Bool) (q r : Nat) :
    Trail w (26+27*q) r → Trail (false::w) (28+32*q) r
 | step29 (w : List Bool) (q r : Nat) :
    Trail w (26+27*q) r → Trail (true::w) (29+32*q) r

theorem physical {w s r} (t : Trail w s r) : Returns s w.length r := by
  induction t with
  | stop s => exact Returns.stop s
  | step28 w q r _ ih => exact Returns.step28 q w.length r ih
  | step29 w q r _ ih => exact Returns.step29 q w.length r ih

theorem lifts (w : List Bool) (v : Nat) (hv : v<256) :
    ∃ r : Nat, r<modulus w ∧ ∀ t : Nat,
      ∃ s : Nat, s%256=v ∧ Trail w (r+modulus w*t) s := by
  induction w with
  | nil =>
    refine ⟨v,hv,fun t => ⟨v+256*t, ?_, Trail.stop _⟩⟩
    omega
  | cons bit w ih =>
    obtain ⟨r, hr, tail⟩ := ih
    let M := modulus w
    have eqM : modulus (bit::w)=32*M := by
      unfold modulus M
      rw [List.length_cons,show 8+5*(w.length+1)=5+(8+5*w.length) by omega,Nat.pow_add]
      rfl
    obtain ⟨q,hq,hmod⟩ := DyadicSelector.existsAffine 26 27 r (8+5*w.length) (by decide)
    change q<M at hq
    change (26+27*q)%M=r%M at hmod
    rw [Nat.mod_eq_of_lt hr] at hmod
    let c := (26+27*q)/M
    have eq : 26+27*q=r+M*c := by
      have hh := Nat.mod_add_div (26+27*q) M
      rw [hmod] at hh
      exact hh.symm
    cases bit with
    | false =>
      refine ⟨28+32*q,by rw [eqM]; omega,?_⟩
      intro t
      obtain ⟨x,hx,book⟩ := tail (c+27*t)
      have V : r+M*(c+27*t)=26+27*(q+M*t) := by
        rw [Nat.mul_add,←Nat.add_assoc,←eq,Nat.mul_add,←Nat.add_assoc]
        congr 1
        ac_rfl
      rw [show modulus w=M by rfl,V] at book
      have b := Trail.step28 w (q+M*t) x book
      refine ⟨x,hx,?_⟩
      rw [eqM,show 28+32*q+32*M*t=28+32*(q+M*t) by rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_assoc]]
      exact b
    | true =>
      refine ⟨29+32*q,by rw [eqM]; omega,?_⟩
      intro t
      obtain ⟨x,hx,book⟩ := tail (c+27*t)
      have V : r+M*(c+27*t)=26+27*(q+M*t) := by
        rw [Nat.mul_add,←Nat.add_assoc,←eq,Nat.mul_add,←Nat.add_assoc]
        congr 1
        ac_rfl
      rw [show modulus w=M by rfl,V] at book
      have b := Trail.step29 w (q+M*t) x book
      refine ⟨x,hx,?_⟩
      rw [eqM,show 29+32*q+32*M*t=29+32*(q+M*t) by rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_assoc]]
      exact b

#print axioms lifts
end GapSixAllWords
