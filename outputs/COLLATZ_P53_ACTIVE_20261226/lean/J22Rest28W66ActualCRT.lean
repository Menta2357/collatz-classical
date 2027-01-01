import J22Rest28W66Guarded1107
namespace J22Rest28W66ActualCRT
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22Rest28W66Guard (c0 cd)
set_option maxHeartbeats 15000000
def C (z : Nat) := c0+cd*z

private theorem residue (a m r p v0 g sd inv k z v : Nat)
    (hg : 0<g) (hd : cd=g*sd) (hm : m=g*p)
    (hinv : inv*sd=1+p*k) (hr : r<p)
    (h0 : C r=a+m*v0) (h : C z=a+m*v) : z%p=r := by
  change c0+cd*r=a+m*v0 at h0
  change c0+cd*z=a+m*v at h
  have e : cd*z+m*v0=cd*r+m*v := by
    apply Nat.add_left_cancel (n:=c0)
    calc
      c0+(cd*z+m*v0) = (c0+cd*z)+m*v0 := by ac_rfl
      _ = (a+m*v)+m*v0 := by rw [h]
      _ = (a+m*v0)+m*v := by ac_rfl
      _ = (c0+cd*r)+m*v := by rw [h0]
      _ = c0+(cd*r+m*v) := by ac_rfl
  have eq : sd*z+p*v0=sd*r+p*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    simp only [Nat.mul_add, ←Nat.mul_assoc]
    rw [hd,hm] at e
    exact e
  have red (x y : Nat) : (inv*(sd*x+p*y))%p=x%p := by
    have mulEq : inv*(sd*x+p*y)=x+p*(k*x+inv*y) := by
      rw [Nat.mul_add,←Nat.mul_assoc,hinv,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      ac_rfl
    rw [mulEq]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [←red z v0,eq,red r v,Nat.mod_eq_of_lt hr]

def DirectHit (z : Nat) : Prop := z%1048576=81846 ∨ z%268435456=57225142 ∨ z%8589934592=7453855670 ∨ z%549755813888=255884955574 ∨ z%1099511627776=1015051980726 ∨ z%4398046511104=698904154038 ∨ z%590295810358705651712=40140341254194532278
theorem directPay (z : Nat) (h : DirectHit z) : Transfer (C z) := by
  rcases h with h|h|h|h|h|h|h
  · have eq : z=81846+1048576*(z/1048576) := by omega
    have hC : C z=317768787+402653184*(3905189807423623+50031545098999707*(z/1048576)) := by
      calc
        C z = C (81846+1048576*(z/1048576)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[0]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=57225142+268435456*(z/268435456) := by omega
    have hC : C z=44969804883+103079215104*(10665738132733846+50031545098999707*(z/268435456)) := by
      calc
        C z = C (57225142+268435456*(z/268435456)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[1]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=7453855670+8589934592*(z/8589934592) := by omega
    have hC : C z=397841843283+3298534883328*(43414523373533391+50031545098999707*(z/8589934592)) := by
      calc
        C z = C (7453855670+8589934592*(z/8589934592)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[2]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=255884955574+549755813888*(z/549755813888) := by omega
    have hC : C z=70218589717587+211106232532992*(23287283865943363+50031545098999707*(z/549755813888)) := by
      calc
        C z = C (255884955574+549755813888*(z/549755813888)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[3]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=1015051980726+1099511627776*(z/1099511627776) := by omega
    have hC : C z=349602131264595+422212465065984*(46188341867972046+50031545098999707*(z/1099511627776)) := by
      calc
        C z = C (1015051980726+1099511627776*(z/1099511627776)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[4]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=698904154038+4398046511104*(z/4398046511104) := by omega
    have hC : C z=54227155600467+1688849860263936*(7950633221898193+50031545098999707*(z/4398046511104)) := by
      calc
        C z = C (698904154038+4398046511104*(z/4398046511104)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[5]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=40140341254194532278+590295810358705651712*(z/590295810358705651712) := by omega
    have hC : C z=95112390872172898862163+226673591177742970257408*(3402164234450684+50031545098999707*(z/590295810358705651712)) := by
      calc
        C z = C (40140341254194532278+590295810358705651712*(z/590295810358705651712)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[6]) _ (by simp [Phase1107AdaptiveDirect.rows])

theorem notGuard (z : Nat) (hz : z%134217728≠91356854) : ¬ Phase1107GuardedCandidate.Cut (C z) := by
  rintro ⟨v, h, _⟩
  apply hz
  have eq : C z=11239179347+17179869184*v := by rw [h]; rfl
  exact residue 11239179347 17179869184 91356854 134217728 102163655328848989 128 150094635296999121 122311217 136779677185022227 z v
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq

theorem notNet (z : Nat) (hz : ¬DirectHit z) : ¬Phase1107AdaptiveNet.Cut (C z) := by
  rintro ⟨rr, hr, v, eq, _⟩
  have hc : rr=Phase1107AdaptiveDirect.rows[0] ∨ rr=Phase1107AdaptiveDirect.rows[1] ∨ rr=Phase1107AdaptiveDirect.rows[2] ∨ rr=Phase1107AdaptiveDirect.rows[3] ∨ rr=Phase1107AdaptiveDirect.rows[4] ∨ rr=Phase1107AdaptiveDirect.rows[5] ∨ rr=Phase1107AdaptiveDirect.rows[6] := by
    simpa [Phase1107AdaptiveDirect.rows] using hr
  rcases hc with h|h|h|h|h|h|h
  · rw [h] at eq
    change C z=317768787+402653184*v at eq
    have hmod := residue 317768787 402653184 81846 1048576 3905189807423623 384 50031545098999707 980627 46789440131947313 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inl hmod)
  · rw [h] at eq
    change C z=44969804883+103079215104*v at eq
    have hmod := residue 44969804883 103079215104 57225142 268435456 10665738132733846 384 50031545098999707 232715923 43374066043011260 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inl hmod))
  · rw [h] at eq
    change C z=397841843283+3298534883328*v at eq
    have hmod := residue 397841843283 3298534883328 7453855670 8589934592 43414523373533391 384 50031545098999707 3453941395 20117268975968992 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inl hmod)))
  · rw [h] at eq
    change C z=70218589717587+211106232532992*v at eq
    have hmod := residue 70218589717587 211106232532992 255884955574 549755813888 23287283865943363 384 50031545098999707 278331848339 25330104877249369 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inr (Or.inl hmod))))
  · rw [h] at eq
    change C z=349602131264595+422212465065984*v at eq
    have hmod := residue 349602131264595 422212465065984 1015051980726 1099511627776 46188341867972046 384 50031545098999707 828087662227 37680824988124538 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmod)))))
  · rw [h] at eq
    change C z=54227155600467+1688849860263936*v at eq
    have hmod := residue 54227155600467 1688849860263936 698904154038 4398046511104 7950633221898193 384 50031545098999707 3027110917779 34435978796530988 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmod))))))
  · rw [h] at eq
    change C z=95112390872172898862163+226673591177742970257408*v at eq
    have hmod := residue 95112390872172898862163 226673591177742970257408 40140341254194532278 590295810358705651712 3402164234450684 384 50031545098999707 186295606145756100243 15789807173056150 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmod)))))))
end J22Rest28W66ActualCRT
