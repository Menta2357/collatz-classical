import ShadowOrientedPrice43Uniform
namespace ShadowOrientedPrice43Plan
open Phase85Unweighted ShadowOrientedChecker ShadowOrientedPrice43Selective
open ShadowOrientedPrice43Uniform
set_option maxHeartbeats 1500000

structure Row where
  idx : Nat
  root : Nat
  modulus : Nat
  rev : Bool
  start : Nat
  stride : Nat

def rowOK (cs : List Cert) (r : Row) : Bool :=
  match cs[r.idx]? with
  | none => false
  | some c =>
    decide (r.root=c.root.at r.start ∧ r.modulus=c.root.d*r.stride ∧ r.rev=c.rev) &&
    uniform c r.start r.stride

theorem rowSound (cs : List Cert) (validcs : cs.all valid=true) (r : Row)
    (ok : rowOK cs r=true) (t : Nat) :
    ¬WMin (r.root+r.modulus*t) r.rev := by
  unfold rowOK at ok
  cases E : cs[r.idx]? with
  | none => simp [E] at ok
  | some c =>
    rw [E,Bool.and_eq_true] at ok
    have lab := of_decide_eq_true ok.1
    have C := certSound c (List.all_eq_true.mp validcs c (List.mem_of_getElem? E)) ok.2 t
    have V : c.root.at (r.start+r.stride*t)=r.root+r.modulus*t := by
      rw [←rebaseAt]
      change c.root.at r.start+c.root.d*r.stride*t=_
      rw [←lab.1,←lab.2.1]
    rw [V,←lab.2.2] at C
    exact C

theorem planSound (cs : List Cert) (validcs : cs.all valid=true) (rs : List Row)
    (ok : rs.all (rowOK cs)=true) (r : Row) (mem : r∈rs) (t : Nat) :
    ¬WMin (r.root+r.modulus*t) r.rev :=
  rowSound cs validcs r (List.all_eq_true.mp ok r mem) t

end ShadowOrientedPrice43Plan
