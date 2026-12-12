import Front4bMarkedInverse
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Front4bMarkedShadow

open A2Header (Physical physical_endpoint)
open A2SecondSwitchWordCompiler (compile_word)
open Front4bMarkedInverse (Mark MarkedStep)
open StagedCylinder (Segment)

/-- The shadow of `x` in the coordinate `x+5=1024*v`. -/
def shadow (v : Nat) : Nat := 362*v-7

private theorem shadowBits {v : Nat} (positive : 0<v) :
    1<shadow v ∧ (shadow v)%2=1 := by
  unfold shadow
  omega

/-- A marked A step becomes the physical word (2,1) with the same clocks. -/
theorem shadowA {x y v z : Nat} (entry : x+5=1024*v) (exit : y+5=1024*z)
    (original : MarkedStep .a x y) : Segment (shadow v) (shadow z) 2 3 7 := by
  have physicalBook : 8*y=9*x+5 := original.book
  have shifted : 8*z=9*v := by omega
  have start := shadowBits (show 0<v by omega)
  have finish := shadowBits (show 0<z by omega)
  have book : 8*shadow z=9*shadow v+7 := by
    unfold shadow
    omega
  exact compile_word [2,1] (by omega) start.2 (by omega) finish.2
    (by intro a ha; simp at ha; omega) book

/-- A marked M step becomes the physical word (1,1,1,1,1,1,5). -/
theorem shadowM {x y v z : Nat} (entry : x+5=1024*v) (exit : y+5=1024*z)
    (original : MarkedStep .m x y) : Segment (shadow v) (shadow z) 7 11 2059 := by
  have physicalBook : 2048*y=2187*x+3767 := original.book
  have shifted : 2048*z=2187*v+3 := by omega
  have start := shadowBits (show 0<v by omega)
  have finish := shadowBits (show 0<z by omega)
  have book : 2048*shadow z=2187*shadow v+2059 := by
    unfold shadow
    omega
  exact compile_word [1,1,1,1,1,1,5] (by omega) start.2 (by omega) finish.2
    (by intro a ha; simp at ha; omega) book

private theorem cancelUnit {a x : Nat} (unit : Nat.gcd 1024 a=1)
    (multiple : 1024∣a*x) : 1024∣x := by
  have clean : 1024∣Nat.gcd 1024 a*x := (Nat.dvd_gcd_mul_iff_dvd_mul).2 multiple
  simpa only [unit, Nat.one_mul] using clean

/-- Every physical M already has the reserve at its starting cut. -/
theorem reserveBeforeM {x y : Nat} (history : MarkedStep .m x y) : 1024∣x+5 := by
  have book : 2048*y=2187*x+3767 := history.book
  have shifted : 2048*(y+5)=2187*(x+5)+3072 := by omega
  have multiple : 1024∣2048*(y+5) := ⟨2*(y+5), by omega⟩
  rw [shifted] at multiple
  exact cancelUnit (by decide : Nat.gcd 1024 2187=1)
    ((Nat.dvd_add_iff_left (by decide : 1024∣3072)).2 multiple)

theorem reserveBackward {x y : Nat} {label : Mark} (history : MarkedStep label x y)
    (later : 1024∣y+5) : 1024∣x+5 := by
  cases label with
  | a =>
      have book : 8*y=9*x+5 := history.book
      have shifted : 8*(y+5)=9*(x+5) := by omega
      have multiple := Nat.dvd_mul_left_of_dvd later 8
      rw [shifted] at multiple
      exact cancelUnit (by decide : Nat.gcd 1024 9=1) multiple
  | m => exact reserveBeforeM history

/-- After any cut of an infinite marked history there must be an M.
    Its reserve carries back through the intervening finite chain. -/
theorem infiniteChainReserve (X : Nat → Nat) (label : Nat → Mark)
    (chain : ∀ i, MarkedStep (label i) (X i) (X (i+1))) (base : Nat) :
    1024∣X base+5 := by
  classical
  have back (n : Nat) : 1024∣X (base+n)+5 → 1024∣X base+5 := by
    induction n with
    | zero => exact fun earlier => earlier
    | succ n ih =>
        intro later
        exact ih (reserveBackward (chain (base+n)) later)
  by_cases future : ∃ n, label (base+n)=.m
  · obtain ⟨n, kind⟩ := future
    have edge := chain (base+n)
    rw [kind] at edge
    exact back n (reserveBeforeM edge)
  · let Y (i : Nat) := X (base+i)
    have origin : Segment (X base) (Y 0) 0 0 0 := ⟨Physical.refl _, by simp [Y]⟩
    have repeats (i : Nat) : Segment (Y i) (Y (i+1)) 2 3 5 := by
      have edge := chain (base+i)
      have onlyA : label (base+i)=.a := by
        cases kind : label (base+i) with
        | a => rfl
        | m => exact (future ⟨i, kind⟩).elim
      rw [onlyA] at edge
      exact edge
    exact (Front4bRechargeReturn.noInfinitePeriod
      (by decide) (by decide) (by decide) Y origin repeats).elim

theorem initialShadowPrice {N X v : Nat} (entry : X+5=1024*v) (height : 4*X<11*N) :
    0<shadow v ∧ (shadow v)%2=1 ∧ shadow v<N := by
  have bits := shadowBits (show 0<v by omega)
  have price : shadow v<N := by unfold shadow; omega
  exact ⟨by omega, bits.2, price⟩

def firstSource (u : Nat) : Nat := 2172*u-5

/-- In the deeper entry cylinder the first exact valuation is two. Its
    terminal is a second positive odd source priced against the original N. -/
theorem firstSourcePrice {N X u : Nat} (entry : X+5=8192*u) (height : X<3*N) :
    0<firstSource u ∧ (firstSource u)%2=1 ∧ firstSource u<N ∧
      2048*(firstSource u+5)=543*(X+5) ∧
      Segment (shadow (8*u)) (firstSource u) 1 2 1 := by
  have positive : 0<u := by omega
  have start := shadowBits (show 0<8*u by omega)
  have bits : 0<firstSource u ∧ (firstSource u)%2=1 ∧ firstSource u<N := by
    unfold firstSource
    omega
  have coefficient : 2048*(firstSource u+5)=543*(X+5) := by
    unfold firstSource
    omega
  have exactFactor : 3*shadow (8*u)+1=4*firstSource u := by
    unfold shadow firstSource
    omega
  exact ⟨bits.1, bits.2.1, bits.2.2, coefficient,
    ⟨Physical.edge (by omega) start.2 bits.1 bits.2.1 (by decide) exactFactor,
      exactFactor.symm⟩⟩

private theorem orbitOne (i : Nat) : orbit 1 i=1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change step (orbit 1 i)=1
      rw [ih]
      have factor := step_mul_four (x:=1) (by decide)
      omega

/-- Along an infinite marked chain with the reserve at every cut, the
    initial shadow has physical checkpoints above one at unbounded times. -/
theorem infiniteShadowNotOne (X v : Nat → Nat) (label : Nat → Mark)
    (reserve : ∀ i, X i+5=1024*v i)
    (chain : ∀ i, MarkedStep (label i) (X i) (X (i+1))) :
    ∀ t, orbit (shadow (v 0)) t≠1 := by
  have next (i : Nat) : ∃ r, 0<r ∧ orbit (shadow (v i)) r=shadow (v (i+1)) := by
    have book := chain i
    cases kind : label i with
    | a =>
        rw [kind] at book
        exact ⟨2, by decide, physical_endpoint (shadowA (reserve i) (reserve (i+1)) book).physical⟩
    | m =>
        rw [kind] at book
        exact ⟨7, by decide, physical_endpoint (shadowM (reserve i) (reserve (i+1)) book).physical⟩
  have visits (n : Nat) : ∃ r, n≤r ∧ orbit (shadow (v 0)) r=shadow (v n) := by
    induction n with
    | zero => exact ⟨0, Nat.le_refl _, rfl⟩
    | succ n ih =>
        obtain ⟨r, lower, old⟩ := ih
        obtain ⟨s, positive, last⟩ := next n
        exact ⟨r+s, by omega, by rw [orbit_add, old, last]⟩
  intro t hit
  obtain ⟨r, lower, visit⟩ := visits t
  have fixed : orbit (shadow (v 0)) r=1 := by
    calc
      _ = orbit (shadow (v 0)) (t+(r-t)) := by rw [Nat.add_sub_of_le lower]
      _ = orbit (orbit (shadow (v 0)) t) (r-t) := orbit_add _ _ _
      _ = 1 := by rw [hit, orbitOne]
  have phase := reserve t
  have above := (shadowBits (show 0<v t by omega)).1
  omega

theorem smallerNonArrival {N : Nat} (X v : Nat → Nat) (label : Nat → Mark)
    (reserve : ∀ i, X i+5=1024*v i)
    (chain : ∀ i, MarkedStep (label i) (X i) (X (i+1))) (height : 4*X 0<11*N) :
    ∃ w, 0<w ∧ w%2=1 ∧ w<N ∧ ∀ t, orbit w t≠1 := by
  obtain ⟨positive, odd, below⟩ := initialShadowPrice (reserve 0) height
  exact ⟨shadow (v 0), positive, odd, below, infiniteShadowNotOne X v label reserve chain⟩

/-- The reserve need not be supplied to price an infinite marked chain. -/
theorem smallerNonArrivalOfChain {N : Nat} (X : Nat → Nat) (label : Nat → Mark)
    (chain : ∀ i, MarkedStep (label i) (X i) (X (i+1))) (height : 4*X 0<11*N) :
    ∃ w, 0<w ∧ w%2=1 ∧ w<N ∧ ∀ t, orbit w t≠1 := by
  let v (i : Nat) := (X i+5)/1024
  have reserve (i : Nat) : X i+5=1024*v i :=
    (Nat.mul_div_cancel' (infiniteChainReserve X label chain i)).symm
  exact smallerNonArrival X v label reserve chain height

theorem noInfiniteMarkedUnderIH {N : Nat} (X : Nat → Nat) (label : Nat → Mark)
    (chain : ∀ i, MarkedStep (label i) (X i) (X (i+1))) (height : 4*X 0<11*N)
    (ih : ∀ w : Nat, 0<w → w%2=1 → w<N → ∃ t, orbit w t=1) : False := by
  obtain ⟨w, positive, odd, below, avoids⟩ := smallerNonArrivalOfChain X label chain height
  obtain ⟨t, hit⟩ := ih w positive odd below
  exact avoids t hit

theorem smallerNonArrivalAfterFirst {N u : Nat} (X v : Nat → Nat) (label : Nat → Mark)
    (reserve : ∀ i, X i+5=1024*v i)
    (chain : ∀ i, MarkedStep (label i) (X i) (X (i+1)))
    (entry : X 0+5=8192*u) (height : X 0<3*N) :
    ∃ w, 0<w ∧ w%2=1 ∧ w<N ∧ ∀ t, orbit w t≠1 := by
  obtain ⟨positive, odd, below, _, first⟩ := firstSourcePrice entry height
  have phase := reserve 0
  have index : v 0=8*u := by omega
  have firstReturn : orbit (shadow (v 0)) 1=firstSource u := by
    rw [index]
    exact physical_endpoint first.physical
  refine ⟨firstSource u, positive, odd, below, ?_⟩
  intro t hit
  apply infiniteShadowNotOne X v label reserve chain (1+t)
  rw [orbit_add, firstReturn, hit]

/-- The five physical books reaching the original E1 short-cut checkpoints. -/
def E1EntryBook (N X : Nat) : Prop :=
  Segment N X 76 119 13950315980682469370822101216318424177 ∨
  Segment N X 77 121 42515561939939866048918207179095444819 ∨
  Segment N X 78 123 130205141811389429892562235657847023609 ∨
  Segment N X 77 121 44071821087623256894712467796645809491 ∨
  Segment N X 78 123 134873919254439602429945017510498117625

private theorem heightFromBook {N X j S B threshold : Nat} (history : Segment N X j S B)
    (large : threshold≤N) (scale : 4*3^j≤11*2^S)
    (margin : 4*(3^j*threshold+B)<11*2^S*threshold) : 4*X<11*N := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
  apply Nat.lt_of_mul_lt_mul_left (a:=2^S)
  calc
    2^S*(4*X) = 4*(2^S*X) := by ac_rfl
    _ = 4*(3^j*(threshold+t)+B) := by rw [history.book]
    _ = 4*(3^j*threshold+B)+(4*3^j)*t := by simp only [Nat.mul_add]; ac_rfl
    _ < (11*2^S)*threshold+(11*2^S)*t :=
      Nat.add_lt_add_of_lt_of_le margin (Nat.mul_le_mul_right t scale)
    _ = 2^S*(11*(threshold+t)) := by rw [← Nat.mul_add]; ac_rfl

/-- The five affine prices are certified from the original books. -/
theorem heightOfE1Entry {N X : Nat} (large : 4831≤N) (entry : E1EntryBook N X) : 4*X<11*N := by
  rcases entry with row | row | row | row | row
  · exact heightFromBook (threshold:=4831) row large (by decide) (by decide)
  · exact heightFromBook (threshold:=24) row (by omega) (by decide) (by decide)
  · exact heightFromBook (threshold:=11) row (by omega) (by decide) (by decide)
  · exact heightFromBook (threshold:=24) row (by omega) (by decide) (by decide)
  · exact heightFromBook (threshold:=11) row (by omega) (by decide) (by decide)

/-- Each of the five physically booked E1 entries excludes an infinite marked
    continuation under odd strong induction at the original seed. -/
theorem noInfiniteMarkedAtE1 {N : Nat} (X : Nat → Nat) (label : Nat → Mark)
    (large : 4831≤N) (entry : E1EntryBook N (X 0))
    (chain : ∀ i, MarkedStep (label i) (X i) (X (i+1)))
    (ih : ∀ w : Nat, 0<w → w%2=1 → w<N → ∃ t, orbit w t=1) : False :=
  noInfiniteMarkedUnderIH X label chain (heightOfE1Entry large entry) ih

end CollatzCharacterBridge.Front4bMarkedShadow

#print axioms CollatzCharacterBridge.Front4bMarkedShadow.shadowA
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.shadowM
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.reserveBeforeM
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.reserveBackward
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.infiniteChainReserve
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.initialShadowPrice
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.firstSourcePrice
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.infiniteShadowNotOne
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.smallerNonArrival
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.smallerNonArrivalOfChain
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.noInfiniteMarkedUnderIH
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.smallerNonArrivalAfterFirst
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.heightOfE1Entry
#print axioms CollatzCharacterBridge.Front4bMarkedShadow.noInfiniteMarkedAtE1
