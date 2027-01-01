import ExponentPortfolioQ19
namespace ExponentLadderCore
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ExponentPortfolioSelector (Good residual)
open Rest28Triple (Get)
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768

def DoubleRule : Prop := ∀ t k u : Nat, k≥8 → 2^99∣u →
    128*4^k*u=9*Q19Second.z.at t+7 → Get (Q19Second.org t) →
    Converges (3*u-1) → Converges (243*u-1)

private theorem next1 (u : Nat) (pos : 0<u) :
    Converges (27*u-1) → Converges (3*(4*u)-1) := by
  have h := shift_meet ⟨26,27⟩ 0 ⟨11,12⟩ 2 (by decide +kernel) (u-1)
  change Converges (26+27*(u-1)) → Converges (11+12*(u-1)) at h
  rw [show 26+27*(u-1)=27*u-1 by omega,show 11+12*(u-1)=3*(4*u)-1 by omega] at h
  exact h

private theorem next2 (u : Nat) (pos : 0<u) :
    Converges (243*u-1) → Converges (3*(16*u)-1) := by
  have h := shift_meet ⟨242,243⟩ 0 ⟨47,48⟩ 4 (by decide +kernel) (u-1)
  change Converges (242+243*(u-1)) → Converges (47+48*(u-1)) at h
  rw [show 242+243*(u-1)=243*u-1 by omega,show 47+48*(u-1)=3*(16*u)-1 by omega] at h
  exact h

private theorem goodSmall (k : Nat) (h : k≤6) : Good k := by
  have cert : ∀ x : Fin 7, Good x.val := by decide +kernel
  exact cert ⟨k,by omega⟩

private theorem assoc1 (k u : Nat) (hk : 0<k) : 4^(k-1)*(4*u)=4^k*u := by
  rw [←Nat.mul_assoc,←Nat.pow_succ,show (k-1).succ=k by omega]

private theorem assoc2 (k u : Nat) (hk : 2≤k) : 4^(k-2)*(16*u)=4^k*u := by
  rw [←Nat.mul_assoc,show 16=4^2 by decide,←Nat.pow_add,show k-2+2=k by omega]

/-- Close every displacement except starting exactly at 7 (which must be
    entered one step earlier). All dependencies are paid against the original. -/
theorem finish (dbl : DoubleRule) (t k u : Nat) (no7 : k≠7)
    (pos : 0<u) (dy : 2^99∣u) (e : 128*4^k*u=9*Q19Second.z.at t+7)
    (get : Get (Q19Second.org t)) :
    Converges (3*u-1) → Converges (27*(4^k*u)-1) := by
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    intro h
    have dy27 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 27≤99 by decide)) dy
    by_cases zero : k=0
    · subst k
      simpa using ExponentPortfolioQ19.real_selector t 0 u (by decide) dy27 e get h
    by_cases one : k≤6 ∨ k=9
    · have good : Good k := by
        rcases one with small|nine
        · exact goodSmall k small
        · subst k; decide
      have a := ExponentPortfolioQ19.real_selector t k u good dy27 e get h
      have q := assoc1 k u (by omega)
      have neweq : 128*4^(k-1)*(4*u)=9*Q19Second.z.at t+7 := by
        rw [Nat.mul_assoc,q,←Nat.mul_assoc]
        exact e
      have newdy : 2^99∣4*u := by
        obtain ⟨v,hv⟩ := dy
        exact ⟨4*v,by rw [hv,Nat.mul_left_comm]⟩
      have result := ih (k-1) (by omega) (4*u) (by omega) (by omega) newdy neweq (next1 u pos a)
      rw [q] at result
      exact result
    · have big : k≥8 := by omega
      have a := dbl t k u big dy e get h
      have q := assoc2 k u (by omega)
      have neweq : 128*4^(k-2)*(16*u)=9*Q19Second.z.at t+7 := by
        rw [Nat.mul_assoc,q,←Nat.mul_assoc]
        exact e
      have newdy : 2^99∣16*u := by
        obtain ⟨v,hv⟩ := dy
        exact ⟨16*v,by rw [hv,Nat.mul_left_comm]⟩
      have result := ih (k-2) (by omega) (16*u) (by omega) (by omega) newdy neweq (next2 u pos a)
      rw [q] at result
      exact result

#print axioms finish
end ExponentLadderCore
