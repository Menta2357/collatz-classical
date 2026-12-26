import J22Rest28W354Union91397
namespace J22Q3Return
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
def GoodQ (q : Nat) := ∃ s n d : Nat, q=3+8*s ∧ 3+9*s=4^n*d ∧ (3^n*d)%16=2
theorem bridge (q : Nat) (hq : GoodQ q) : Converges (9*q+2) → Converges q := by
  obtain ⟨s,n,d,rfl,e,ok⟩ := hq
  have f := Q167.descend n d ok
  rw [←e] at f
  have l := shift_meet ⟨29,72⟩ 3 ⟨11,27⟩ 0 (by decide +kernel) s
  have r := shift_meet ⟨4,9⟩ 0 ⟨3,8⟩ 3 (by decide +kernel) s
  dsimp [Prog.at] at l r
  rw [show 2+3*(3+9*s)=11+27*s by omega,show 1+(3+9*s)=4+9*s by omega] at f
  rw [show 9*(3+8*s)+2=29+72*s by omega]
  exact fun h => r (f (l h))

theorem adaptiveFromBridge (h u m q : Nat) (eq : u+1=2^h*m) (ok : 3^h*m=4*q+1) (bridgeQ : Converges (9*q+2) → Converges q) :
    Converges (3*u+2) → Converges u := by
  induction h generalizing u m with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at eq ok
    have z := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) q
    have r := shift_meet ⟨0,1⟩ 0 ⟨0,4⟩ 2 (by decide +kernel) q
    dsimp [Prog.at] at z r
    rw [show u=4*q by omega, show 3*(4*q)+2=2+12*q by omega]
    rw [show 2+9*q=9*q+2 by omega] at z
    exact fun a => (bridgeQ (z a) |> fun b => by simpa using r (by simpa using b))
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq ok
    rw [show 2^h*(2*m)=2*(2^h*m) by ac_rfl] at eq
    have step := ih (3*(u/2)+2) (3*m) (by
      rw [show 2^h*(3*m)=3*(2^h*m) by ac_rfl]
      omega) ok
    have l := shift_meet ⟨5,6⟩ 1 ⟨8,9⟩ 0 (by decide +kernel) (u/2)
    have r := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) (u/2)
    dsimp [Prog.at] at l r
    rw [show 5+6*(u/2)=3*u+2 by omega,
        show 8+9*(u/2)=3*(3*(u/2)+2)+2 by omega] at l
    rw [show 1+2*(u/2)=u by omega, show 2+3*(u/2)=3*(u/2)+2 by omega] at r
    exact fun a => r (step (l a))
theorem adaptive (h u m q : Nat) (eq : u+1=2^h*m) (ok : 3^h*m=4*q+1) (hq : GoodQ q) :
    Converges (3*u+2) → Converges u :=
  adaptiveFromBridge h u m q eq ok (bridge q hq)
end J22Q3Return
