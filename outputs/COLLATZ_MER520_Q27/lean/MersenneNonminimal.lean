import MersenneProjection
import MersenneDigits
import MersenneRecover

namespace MersenneNonminimal
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit oddCount)
open MersenneFirstGate (Source Paid Avoids)
open MersenneRecover (Terminal recover recover_exact relaxed)
open MersenneOddBudget (anchor source_bound clock_bound)
open MersenneDigits (period)
open MersenneProjection (obstruction)
set_option maxHeartbeats 1500000

def Domain (corridor : Nat → Prop) (i m : Nat) : Prop :=
  4 ≤ m ∧ m%6=4 ∧ ¬corridor m ∧ 9*i+7=2^m

def search (i m b : Nat) : List Nat :=
  recover i (m+1+b) (orbit (Y i) m) (2*(m+1+b))

/-- The extra fuel bound is automatic, even for arbitrarily long even runs. -/
theorem search_exact {i m b p : Nat} (entry : 9*i+7=2^m) :
    p ∈ search i m b ↔
      Terminal i p ∧ ∃ k, orbit p k=orbit (Y i) m ∧ oddCount p k ≤ m+1+b := by
  unfold search
  rw [recover_exact]
  constructor
  · rintro ⟨t,k,_,meet,c⟩
    exact ⟨t,k,meet,c⟩
  · rintro ⟨t,k,meet,c⟩
    obtain ⟨pos,lt⟩ := source_bound entry (relaxed t)
    have bound : 3*2^m ≤ orbit (Y i) m+1 := by
      rw [anchor entry,pow_succ,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    have fuel := clock_bound (k:=k) pos (by omega)
    exact ⟨t,k,by omega,meet,c⟩

/-- This lower bound applies even if an oracle were to pay all companions. -/
def Barrier (i m b : Nat) : Prop :=
  ∀ p k, Source i p → orbit p k=orbit (Y i) m → m+1+b < oddCount p k

theorem empty_of_barrier {i m b : Nat} (entry : 9*i+7=2^m) (bad : Barrier i m b) :
    search i m b=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p found
  obtain ⟨t,k,meet,c⟩ := (search_exact entry).mp found
  exact Nat.not_lt_of_ge c (bad p k (relaxed t) meet)

/-- For every budget scale there is a failing input even after allowing
    arbitrarily many nonminimal jumps anywhere in the word. -/
theorem disjoint_barrier (corridor : Nat → Prop)
    (subset : ∀ m, corridor m → m%162=4) (b : Nat) :
    ∃ i m, Domain corridor i m ∧ m%18=16 ∧ period b ≤ m ∧ m < period (b+1) ∧
      Barrier i m b ∧ search i m b=[] := by
  obtain ⟨m,i,q,phase,lo,hi,entry,dg⟩ := MersenneDigits.disjoint b
  have out : ¬corridor m := by
    intro h
    have := subset m h
    omega
  have bar : Barrier i m b := fun _ _ src meet =>
    obstruction entry (.inl rfl) dg src meet
  exact ⟨i,m,⟨by omega,by omega,out,entry⟩,phase,lo,hi,bar,empty_of_barrier entry bar⟩

theorem shared_barrier {m i : Nat} (phase : m%162=4) (entry : 9*i+7=2^m) :
    Barrier i m 2 := by
  have hm : m=4+162*(m/162) := by omega
  have dg : 2^m%243=16 := by
    conv in 2^m => rw [hm,pow_add,pow_mul]
    have eq : ((2:Nat)^162)^(m/162)%243=1 := by
      rw [Nat.pow_mod,show (2:Nat)^162%243=1 by decide,one_pow]
      decide
    rw [Nat.mul_mod,eq]
    decide
  have digits : 2^m=16+3^(2+3)*(2^m/243) := by norm_num; omega
  exact fun _ _ src meet => obstruction entry (.inr rfl) digits src meet

theorem shared_scale (corridor : Nat → Prop) {b : Nat} (hb : 2 ≤ b)
    (out : ¬corridor (4+period b)) :
    ∃ i, Domain corridor i (4+period b) ∧ (4+period b)%162=4 ∧
      Barrier i (4+period b) b ∧ search i (4+period b) b=[] := by
  obtain ⟨i,q,phase,_,_,entry,dg⟩ := MersenneDigits.shared hb
  have bar : Barrier i (4+period b) b := fun _ _ src meet =>
    obstruction entry (.inr rfl) dg src meet
  exact ⟨i,⟨by omega,by omega,out,entry⟩,phase,bar,empty_of_barrier entry bar⟩

theorem no_uniform_after (corridor : Nat → Prop)
    (subset : ∀ m, corridor m → m%162=4) (cut : Nat) :
    ¬ (∀ i m b, Domain corridor i m → cut ≤ m → period b ≤ m → m < period (b+1) →
      ∃ p k, Source i p ∧ orbit p k=orbit (Y i) m ∧ oddCount p k ≤ m+1+b) := by
  intro select
  have large : cut ≤ period cut := by
    clear select
    have h : cut+1 ≤ 3^cut := by
      induction cut with
      | zero => decide
      | succ e ih => rw [pow_succ]; omega
    unfold period
    omega
  obtain ⟨i,m,d,_,lo,hi,bar,_⟩ := disjoint_barrier corridor subset cut
  obtain ⟨p,k,src,meet,c⟩ := select i m cut d (large.trans lo) lo hi
  exact Nat.not_lt_of_ge c (bar p k src meet)

/-- External arithmetic input only, from NEXO-MERSENNE-ODD-TERNARY-NOCUT-01. -/
def NexoResidue (corridor : Nat → Prop) : Prop :=
  ∀ m, corridor m → ∃ t : Nat, 2^m=9*(4311410339683441+2282521714753536*t)+7

theorem outside_shared {corridor : Nat → Prop} (nexo : NexoResidue corridor)
    {m : Nat} (digits : 2^m%2187=16) : ¬corridor m := by
  intro mem
  obtain ⟨t,eq⟩ := nexo m mem
  omega

theorem four_outside {corridor : Nat → Prop} (nexo : NexoResidue corridor) :
    Domain corridor 1 4 :=
  ⟨by decide,by decide,outside_shared nexo (by decide),by decide⟩

theorem shared_disjoint {corridor : Nat → Prop} (nexo : NexoResidue corridor)
    {b : Nat} (hb : 4 ≤ b) :
    ∃ i, Domain corridor i (4+period b) ∧ (4+period b)%162=4 ∧
      Barrier i (4+period b) b ∧ search i (4+period b) b=[] := by
  obtain ⟨_,q,_,_,_,_,dg⟩ := MersenneDigits.shared (show 2 ≤ b by omega)
  have he : 3^(b+3)*q=2187*(3^(b-4)*q) := by
    rw [show b+3=7+(b-4) by omega,pow_add,mul_assoc]
    rfl
  exact shared_scale corridor (by omega) (outside_shared nexo (by omega))

/-- The first shared exponent needs a lower pair with an independent companion.
    Clock 59 is excluded by a closed bound for X(0)=2 and Y(0)=20. -/
theorem first_four {p r k : Nat} (src : Source 1 p)
    (meet : orbit p r=orbit (Y 1) k) : 60 ≤ k := by
  have small : p=2 ∨ p=20 := by
    unfold Source Paid X Y at src
    rcases src with h | ⟨j,lt,a⟩ <;> omega
  have avoid : Avoids 40 p := by
    intro t
    have inv : orbit p t ≤ 5 ∨ orbit p t=8 ∨ orbit p t=10 ∨ orbit p t=20 := by
      induction t with
      | zero => change p ≤ 5 ∨ p=8 ∨ p=10 ∨ p=20; omega
      | succ t ih =>
        rw [TerrasClock.orbit_succ]
        unfold TerrasClock.shortcut
        split <;> omega
    omega
  exact Nat.lt_of_not_ge (fun le => MersenneFirstGate.forbid_earlier avoid
    (by decide +kernel : orbit (Y 1) 59=40) r k le meet)

theorem exact_four :
    (∀ p, ¬Paid 1 p) ∧ orbit (Y 1) 60=Y 0 ∧ orbit (X 0) 1=1 ∧
      orbit (X 1) 4=1 ∧ orbit (Y 0) 6=1 := by
  constructor
  · intro p
    unfold Paid
    omega
  · decide +kernel

end MersenneNonminimal
