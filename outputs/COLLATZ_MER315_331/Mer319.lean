import Mer318

namespace Mer319
open Mer315

abbrev State := Nat × Int

def upper (C : Int) (v : Fin 2) : Nat := (((v.val : Int)+C)%2).toNat

def step (s : State) (v : Fin 2) : State :=
  let u := upper s.2 v
  let l := s.1+u-v.val
  if v.val ≤ s.1+u then
    (l, (3^u*s.2+(u:Int)-3^l*(v.val:Int))/2)
  else (1,(1-3*s.2)/2)

def physical (H M L p b : Nat) : State :=
  let u := bit H (p+L) b
  let v := bit M p b
  let A := next H (p+L) b
  let B := next M p b
  let l := L+u-v
  if v ≤ L+u then (l,gap A B l) else (1,gap B A 1)

noncomputable def potential (s : State) := Mer318.V s.1 s.2

theorem upper_lt (C : Int) (v : Fin 2) : upper C v < 2 := by
  unfold upper
  omega

theorem realization (L : Nat) (C : Int) :
    gap (((3:Int)^L*(C.natAbs:Int)+C).toNat) C.natAbs L=C := by
  have large := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by decide : (1:Int)≤3) (n:=L)) (Int.natCast_nonneg C.natAbs)
  unfold gap
  omega

theorem matchBit (H M L p b : Nat) (hb : b<2) (v : Fin 2)
    (low : bit M p b=v.val) :
    physical H M L p b=step (L,gap H M L) v := by
  have U : bit H (p+L) b<2 := Nat.mod_lt _ (by decide)
  have parity := Mer318.pairBits H M L p b hb
  have up : upper (gap H M L) v=bit H (p+L) b := by unfold upper; omega
  unfold physical step
  dsimp only
  rw [up,←low]
  rcases transition H M L p b with ⟨le,_,book⟩ | ⟨z,u,w,_,book⟩
  · rw [if_pos le,if_pos le,←book]
    congr 1
    omega
  · have no : ¬bit M p b ≤ L+bit H (p+L) b := by omega
    rw [if_neg no,if_neg no,←book]
    congr 1
    omega

theorem permutation (H M L p : Nat) :
    let s : State := (L,gap H M L)
    (physical H M L p 0=step s 0 ∧ physical H M L p 1=step s 1) ∨
    (physical H M L p 0=step s 1 ∧ physical H M L p 1=step s 0) := by
  rcases halves M p with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨matchBit H M L p 0 (by decide) 0 a,matchBit H M L p 1 (by decide) 1 b⟩
  · exact .inr ⟨matchBit H M L p 0 (by decide) 1 a,matchBit H M L p 1 (by decide) 0 b⟩

theorem physicalValue (H M L p b : Nat) :
    potential (physical H M L p b)=Mer318.childV H M L p b := by
  rw [Mer318.oriented]
  unfold physical
  dsimp only
  split <;> rfl

theorem sum (H M L p : Nat) :
    Mer318.childV H M L p 0 + Mer318.childV H M L p 1 =
      potential (step (L,gap H M L) 0) + potential (step (L,gap H M L) 1) := by
  rw [←physicalValue,←physicalValue]
  rcases permutation H M L p with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,add_comm]

theorem drift (s : State) (out : Mer318.Outside s.1 s.2) :
    (potential (step s 0)+potential (step s 1))/2 + Mer316.lam^(s.1-1) ≤ potential s := by
  rcases s with ⟨L,C⟩
  let M := C.natAbs
  let H := ((3:Int)^L*(M:Int)+C).toNat
  have g : gap H M L=C := realization L C
  have h := Mer318.drift H M L 0 (by rw [g]; exact out)
  rw [sum,g] at h
  exact h

theorem strictDrift (s : State) (out : Mer318.Outside s.1 s.2) :
    (potential (step s 0)+potential (step s 1))/2 < potential s := by
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (pow_pos Mer318.lamPos _)) (drift s out)

end Mer319
