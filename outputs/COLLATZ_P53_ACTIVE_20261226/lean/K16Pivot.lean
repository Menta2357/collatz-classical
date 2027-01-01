import ExpandedK16
namespace K16Pivot
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

-- The old even label is never an induction hypothesis.
theorem zeroStop (d : Nat) (ok : ReverseQ64.Terminal d) :
    ¬ ReverseAdaptiveQ64.Guard (9*(7+9*d)-1) := by
  rintro ⟨h,b,e,g⟩
  have shape : d%16=2 ∨ d%16=6 ∨ d%16=14 := by
    unfold ReverseQ64.Terminal at ok
    omega
  clear ok
  cases h with
  | succ h =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    omega
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e g
    rcases g with g|⟨a,ga,s,n,r,ha,_,_⟩ <;> omega

theorem first (k : Nat) :
    Converges (27*(7+4*k)-1) → Converges (9*(7+4*k)-1) := by
  have h := ReverseAdaptiveQ64.adaptive 0 (9*(7+4*k)-1) (9*(7+4*k))
    (by simp only [Nat.pow_zero,Nat.one_mul];omega)
    (.inl (by simp only [Nat.pow_zero,Nat.one_mul];omega))
  rw [show 3*(9*(7+4*k)-1)+2=27*(7+4*k)-1 by omega] at h
  exact h

theorem pivot (k : Nat) (g : Offset4Macro.Guard (17+18*k)) :
    Converges (3*(4*(7+8*k))-1) → Converges (4*(7+8*k)) := by
  have l := shift_meet ⟨83,96⟩ 2 ⟨188,216⟩ 0 (by decide +kernel) k
  have m := shift_meet ⟨62,72⟩ 2 ⟨47,54⟩ 0 (by decide +kernel) k
  have r := shift_meet ⟨17,18⟩ 0 ⟨28,32⟩ 4 (by decide +kernel) k
  dsimp only [Prog.at] at l m r
  have f := first (2*k)
  have last := ShadowMacroSymm.offset4Rule _ g
  rw [show 3*(17+18*k)-4=47+54*k by omega] at last
  rw [show 27*(7+4*(2*k))-1=188+216*k by omega,
      show 9*(7+4*(2*k))-1=62+72*k by omega] at f
  rw [show 3*(4*(7+8*k))-1=83+96*k by omega,show 4*(7+8*k)=28+32*k by omega]
  exact fun h => r (last (m (f (l h))))

theorem higherStop (v : Nat) : ¬ Offset4Macro.Guard (17+324*v) := by
  rintro (⟨q,e,_⟩|⟨q,e,_⟩) <;> omega

theorem transfer (u k : Nat) (g : K16Q64.guard u)
    (hy : y.at u=4*(7+8*k)) (term : Offset4Macro.Guard (17+18*k))
    (get : ExpandedK16.BelowParent (A.at u)) : Transfer (A.at u) := by
  obtain ⟨bb,ii,jj,pp⟩ := ExpandedK16.leaves u get
  apply K16Q64.conditional u g _ bb ii jj pp
  rw [hy]
  exact pivot k term

theorem family (v : Nat) (get : ExpandedK16.BelowParent (A.at (9062+32768*v))) :
    Transfer (A.at (9062+32768*v)) := by
  let u := 9062+32768*v
  let s := (z.at u-2)/4
  let d := (1+3*s)/4
  have hz : z.at u=2+4*s ∧ 1+3*s=4*d ∧ d%2048=146 := by
    dsimp [s,d,z,u,Prog.at];omega
  have good : K16Q64.guard u := by
    refine ⟨s,1,d,hz.1,by rw [Nat.pow_one];exact hz.2.1,?_⟩
    rw [Nat.pow_one]
    unfold ReverseQ64.Terminal
    omega
  let k := 9*d/2
  have hy : y.at u=4*(7+8*k) := by
    have e : y.at u=27*z.at u+10 := by dsimp [y,z,Prog.at];omega
    unfold k
    omega
  apply transfer u k good hy _ get
  let a := (17+18*k-3)/16
  have ha : 17+18*k=16*a+3 ∧ a%128=100 := by dsimp [a,k];omega
  let q := 9*a/2
  have hq : 9*a=2*q ∧ q%64=2 := by unfold q;omega
  refine Or.inr ⟨a,ha.1,Or.inr ⟨q,by omega,0,q,by simp [Nat.add_comm],?_⟩⟩
  simp only [Nat.pow_zero,Nat.one_mul]
  exact Or.inl hq.2
end K16Pivot
