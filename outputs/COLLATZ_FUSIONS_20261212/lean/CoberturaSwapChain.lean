import CoberturaInverted

namespace CollatzCharacterBridge.CoberturaSwapChain

open CoberturaInverted (X Y Converges converges_shift single_swap)
open TerrasClock (orbit orbit_add)

set_option maxHeartbeats 850000

/-- False selects the left partner. True selects the right partner. -/
def side (reverse : Bool) (v : Nat) : Nat := if reverse then Y v else X v

def Directed (reverse : Bool) (v : Nat) : Prop :=
  Converges (side reverse v) → Converges (side (!reverse) v)

def directionAfter (reverse : Bool) (k : Nat) : Bool :=
  if k%2=0 then reverse else !reverse

/-- Every nonempty edge is one of the actually certified nine-step swaps. -/
inductive Chain : Nat → Nat → Nat → Prop
  | stop (v : Nat) : Chain v v 0
  | prepend {m w k : Nat} :
      Chain (23+27*m) w k → Chain (448+512*m) w (k+1)

theorem chain_clocks {v w k : Nat} (trail : Chain v w k) (reverse : Bool) :
    orbit (side reverse v) (9*k)=side (directionAfter reverse k) w := by
  induction trail generalizing reverse with
  | stop v => simp [orbit,directionAfter]
  | @prepend m w k trail ih =>
    have parity : (k+1)%2=0 ↔ ¬k%2=0 := by omega
    have flip : directionAfter (!reverse) k=directionAfter reverse (k+1) := by
      by_cases even : k%2=0 <;> simp [directionAfter,parity,even]
    have first : orbit (side reverse (448+512*m)) 9=side (!reverse) (23+27*m) := by
      cases reverse
      · exact (single_swap m).1
      · exact (single_swap m).2.1
    rw [show 9*(k+1)=9+9*k by omega,orbit_add,first,ih,flip]

private theorem direction_neg (reverse : Bool) (k : Nat) :
    directionAfter (!reverse) k= !(directionAfter reverse k) := by
  by_cases even : k%2=0 <;> simp [directionAfter,even]

theorem chain_direction {v w k : Nat} (trail : Chain v w k) (reverse : Bool) :
    Directed reverse v ↔ Directed (directionAfter reverse k) w := by
  have source := converges_shift (side reverse v) (9*k)
  have target := converges_shift (side (!reverse) v) (9*k)
  rw [chain_clocks trail reverse] at source
  rw [chain_clocks trail (!reverse),direction_neg] at target
  exact ⟨fun h hx => target.mpr (h (source.mp hx)),
    fun h hx => target.mp (h (source.mpr hx))⟩

/-- The arithmetic reserve removes nine dyadic factors per actual swap. -/
theorem swap_balance (m : Nat) :
    512*(97*(23+27*m)+64)=27*(97*(448+512*m)+64) := by omega

theorem chain_balance {v w k : Nat} (trail : Chain v w k) :
    512^k*(97*w+64)=27^k*(97*v+64) := by
  induction trail with
  | stop v => simp
  | @prepend m w k tail ih =>
    rw [Nat.pow_succ 512 k,Nat.pow_succ 27 k]
    calc
      _ = 512*(512^k*(97*w+64)) := by ac_rfl
      _ = 512*(27^k*(97*(23+27*m)+64)) := by rw [ih]
      _ = 27^k*(512*(97*(23+27*m)+64)) := by ac_rfl
      _ = 27^k*(27*(97*(448+512*m)+64)) := by rw [swap_balance]
      _ = _ := by ac_rfl

theorem phase_iff_reserve (v : Nat) : v%512=448 ↔ 512∣97*v+64 := by
  constructor
  · intro inverted
    let m := v/512
    exact ⟨85+97*m,by dsimp only [m]; omega⟩
  · rintro ⟨q,h⟩
    have equiv : 417*(97*v+64)=v+64+512*(79*v+52) := by omega
    rw [h] at equiv
    omega

/-- This characterizes the exact count without using a logarithm or
a valuation function. Together these two divisibilities express
k = floor(ν₂(97v+64)/9). -/
theorem exact_depth {v w k : Nat} (trail : Chain v w k) (stopped : w%512≠448) :
    (512^k∣97*v+64) ∧ ¬512^(k+1)∣97*v+64 := by
  have book := chain_balance trail
  have raw : 512^k∣27^k*(97*v+64) := ⟨_,book.symm⟩
  have cop : Nat.gcd (512^k) (27^k)=1 :=
    Nat.pow_gcd_pow_of_gcd_eq_one (by decide : Nat.gcd 512 27=1)
  have disc := Nat.dvd_gcd_mul_iff_dvd_mul.mpr raw
  rw [cop,Nat.one_mul] at disc
  refine ⟨disc,?_⟩
  rintro ⟨q,h⟩
  have multiplied : 512^(k+1)∣27^k*(97*v+64) :=
    ⟨27^k*q,by rw [h]; ac_rfl⟩
  rw [←book,Nat.pow_succ] at multiplied
  have live : 0<(512:Nat)^k := Nat.pow_pos (by decide)
  have next := (Nat.mul_dvd_mul_iff_left live).mp multiplied
  exact stopped ((phase_iff_reserve w).mpr next)

/-- Continue taking swaps while the actual inverted return is present.
The parameter strictly decreases on each edge. -/
theorem terminates (v : Nat) :
    ∃ w k, Chain v w k ∧ w≤v ∧ w%512≠448 ∧
      (v%512=448 → w<v) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases inverted : v%512=448
    · let m := v/512
      have form : v=448+512*m := by dsimp only [m]; omega
      have step : 23+27*m<v := by omega
      obtain ⟨w,k,trail,bound,stopped,_⟩ := ih (23+27*m) step
      have less : w<v := Nat.lt_of_le_of_lt bound step
      exact ⟨w,k+1,form.symm ▸ Chain.prepend trail,Nat.le_of_lt less,stopped,fun _ => less⟩
    · exact ⟨v,0,Chain.stop v,Nat.le_refl _,inverted,fun h => False.elim (inverted h)⟩

/-- For an initially inverted pair there is a strictly lower terminal
with no further swap in this family. Its parity decides which arrow
would have to be supplied by the lower parameter. -/
theorem terminal_direction {v : Nat} (inverted : v%512=448) (reverse : Bool) :
    ∃ w k, w<v ∧ w%512≠448 ∧ Chain v w k ∧
      orbit (side reverse v) (9*k)=side (directionAfter reverse k) w ∧
      orbit (side (!reverse) v) (9*k)=side (!(directionAfter reverse k)) w ∧
      (Directed reverse v ↔ Directed (directionAfter reverse k) w) := by
  obtain ⟨w,k,trail,_,last,strict⟩ := terminates v
  refine ⟨w,k,strict inverted,last,trail,chain_clocks trail reverse,?_,chain_direction trail reverse⟩
  rw [chain_clocks trail (!reverse),direction_neg]

end CollatzCharacterBridge.CoberturaSwapChain
