import ShadowChargeUniformLink

namespace ShadowChargeUniform
open TerrasClock P53Balance CollatzCharacterBridge.CoberturaInverted
open ShadowChargePrice ShadowChargeChain ShadowChargeUniformLink
set_option maxHeartbeats 1500000

theorem uniformRank {a D b e : Nat} (base : NewDown a b)
    (price : 4096*AutoRank.wt weights522 b*e < 729*AutoRank.wt weights522 a*D)
    (S q t : Nat) (periodDiv : period weights522 ∣ S) :
    NewDown (a+D*(S*q)*t) (b+e*(S*q)*t) := by
  let c := S*q
  have hc : period weights522 ∣ c := Nat.dvd_mul_right_of_dvd periodDiv _
  have ha : period weights522 ∣ D*c := Nat.dvd_mul_left_of_dvd hc _
  have hb : period weights522 ∣ e*c := Nat.dvd_mul_left_of_dvd hc _
  change NewDown (a+(D*c)*t) (b+(e*c)*t)
  unfold NewDown newRank AutoRank.rank at *
  rw [stable _ _ _ hb,stable _ _ _ ha,AutoRank.expand,AutoRank.expand,
    Nat.mul_add 4096,Nat.mul_add 729]
  have h := Nat.mul_le_mul_right (2*c*t) (Nat.le_of_lt price)
  have he : 4096*(AutoRank.wt weights522 b*(2*(e*c))*t) ≤
      729*(AutoRank.wt weights522 a*(2*(D*c))*t) := by
    calc
      _ = (4096*AutoRank.wt weights522 b*e)*(2*c*t) := by ac_rfl
      _ ≤ (729*AutoRank.wt weights522 a*D)*(2*c*t) := h
      _ = _ := by ac_rfl
  exact Nat.add_lt_add_of_lt_of_le base he

theorem xAffine (j e S q t : Nat) :
    X (j+e*(S*q)*t)=X j+(3*e)*(S*q)*t := by
  unfold X
  simp only [Nat.mul_add,Nat.mul_assoc]
  omega

theorem yAffine (j e S q t : Nat) :
    Y (j+e*(S*q)*t)=Y j+(27*e)*(S*q)*t := by
  unfold Y
  simp only [Nat.mul_add,Nat.mul_assoc]
  omega

/-- A common parameter scale for the complete priced chain,
    with rank strict and actual orbit meetings at every t. -/
theorem liftChain {org D y dy x dx js}
    (r : PricedChain org D y dy x dx js) :
    ∃ S : Nat, 0<S ∧ period weights522 ∣ S ∧ ∀ q t : Nat,
      (∀ j, NewDown (org+D*(S*q)*t) j → Transfer j) →
      Converges (x+dx*(S*q)*t) → Converges (y+dy*(S*q)*t) := by
  induction r with
  | finish link =>
    obtain ⟨K,pos,hit⟩ := liftLink link
    let M := period weights522
    refine ⟨K*M,Nat.mul_pos pos fixedPeriodPos,Nat.dvd_mul_left M K,?_⟩
    intro q t _ hx
    simpa only [Nat.mul_assoc] using (hit (M*q) t).mp (by simpa only [Nat.mul_assoc] using hx)
  | @step x dx j e rest pos base price first tail ih =>
    obtain ⟨K,hK,hit⟩ := liftLink first
    obtain ⟨L,hL,hM,run⟩ := ih
    let S := K*L
    have div : period weights522 ∣ S := Nat.dvd_mul_left_of_dvd hM K
    refine ⟨S,Nat.mul_pos hK hL,div,?_⟩
    intro q t pay hx
    have H := (hit (L*q) t).mp (by simpa [S,Nat.mul_assoc] using hx)
    have H' : Converges (X j+(3*e)*(S*q)*t) := by simpa [S,Nat.mul_assoc] using H
    rw [← xAffine] at H'
    have low := uniformRank base price S q t div
    have hy := pay _ low H'
    rw [yAffine] at hy
    have pay' : ∀ i, NewDown (org+D*(L*(K*q))*t) i → Transfer i := by
      simpa only [S,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using pay
    have hy' : Converges (Y j+(27*e)*(L*(K*q))*t) := by
      simpa only [S,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hy
    have out := run (K*q) t pay' hy'
    simpa only [S,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using out

/-- Existence of an infinite positive-step cylinder covered conditionally
    by strictly lower-ranked sources, from a balanced known-base packet list.
    Not a claim that all survivors lie in one of these cylinders. -/
theorem uniformTransfer (p : Packet) (ps : List Packet)
    (balanced : total ps=p.charge) (base : ∀ j ∈ ps, NewDown p.i j.i)
    (modulus : Nat) (hm : 0<modulus) :
    ∃ d : Nat, 0<d ∧ modulus ∣ d ∧ ∀ t,
      (∀ j, NewDown (p.i+d*t) j → Transfer j) → Transfer (p.i+d*t) := by
  obtain ⟨D,hD,r⟩ := pricedRoute p ps balanced base
  obtain ⟨S,hS,_,run⟩ := liftChain r
  let d := D*(S*modulus)
  refine ⟨d,Nat.mul_pos hD (Nat.mul_pos hS hm),?_,?_⟩
  · exact ⟨D*S,by unfold d; ac_rfl⟩
  · intro t pay hx
    have H : Converges (X p.i+(3*D)*(S*modulus)*t) := by
      rw [← xAffine]; exact hx
    have out := run modulus t pay H
    rw [← yAffine] at out
    exact out

end ShadowChargeUniform
