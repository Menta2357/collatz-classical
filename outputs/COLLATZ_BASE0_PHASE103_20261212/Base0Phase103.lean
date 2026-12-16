import CollatzResidualBase0Reserve15Whole

/-! The two-auxiliary route extends from exact reserve 15 to the full
    order-10 phase with sigma = 3. All clocks refer to the shortcut map. -/
namespace Base0Phase103
open CollatzCharacterBridge.CoberturaInverted Base0Regional574 Base0Variable620
open Base0Orders10To12 (sigma pivotIndex LocalIH)
open VecinosResiduals
open Base0Reserve15Witness (Outside)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def t (z : Nat) := 3692 + 4096*z
def d (z : Nat) := 7887 + 8748*z
def v (z : Nat) := 12936651 + 14348907*z
def i (z : Nat) := 34033404 + 37748736*z
def S (z : Nat) := 76575161 + 84934656*z

def Phase (x : Nat) : Prop :=
  x%1024 = 620 ∧ ∃ c, B x + 1 = 2^10*c ∧ c%2 = 1 ∧ sigma (G 10 c) = 3

theorem historical (z : Nat) :
    t z % 1024 = 620 ∧ B (t z)+1 = 2^10*d z ∧ d z%2 = 1 ∧
    sigma (G 10 (d z)) = 3 ∧ pivotIndex 10 (d z) = v z := by
  have g : G 10 (d z) % 4 = 3 := by
    change 6561 * d z % 4 = 3
    unfold d
    omega
  refine ⟨by unfold t; omega,?_,by unfold d; omega,?_,?_⟩
  · change 1883+2187*(3692+4096*z)+1=1024*(7887+8748*z)
    omega
  · unfold sigma
    rw [g]
    rfl
  · unfold pivotIndex Base0Early620.J
    rw [g, if_neg (by decide : (3:Nat) ≠ 1)]
    change ((3*(6561*(7887+8748*z))-1)/4-2)/3=12936651+14348907*z
    omega

set_option maxHeartbeats 300000 in
theorem phase_iff (x : Nat) : Phase x ↔ ∃ z, x = t z := by
  constructor
  · rintro ⟨hx,c,h,odd,sg⟩
    have hc : c%4 = 3 := by
      change (if (6561*c)%4=1 then 1 else 3) = (3:Nat) at sg
      rw [Nat.mul_mod, show 6561%4 = 1 by decide, Nat.one_mul, Nat.mod_mod] at sg
      split at sg
      · contradiction
      · clear h hx
        omega
    have ex : x=620+1024*(x/1024) := by omega
    have e : c=1326+2187*(x/1024) := by
      unfold B at h
      clear sg hx odd hc
      omega
    rw [e,Nat.add_mod,Nat.mul_mod,show 1326%4=2 by decide,
        show 2187%4=3 by decide] at hc
    have y : (x/1024)%4=3 := by
      clear h sg odd hx ex e
      generalize x/1024 = m at *
      omega
    clear h sg odd hx hc e
    exact ⟨(x/1024)/4, by unfold t; omega⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨p,h,o,s,_⟩ := historical z
    exact ⟨p,d z,h,o,s⟩

theorem origin (z : Nat) : Path (X (w (t z))) 25 (X (v z)) 13 128486974
    "EOOEOOEOOEOEEEOEEEEOOOOEO" := by
  have b : Path 816801782 25 38809955 13 128486974 "EOOEOOEOOEOEEEOEEEEOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (w (t z)) = 816801782+2^25*(27*z) by unfold X w t; omega,
      show X (v z) = 38809955+3^13*(27*z) by unfold X v; omega]
  exact liftPath b (27*z)

theorem fromAux (z : Nat) : Path (X (i z)) 2 (S z) 1 2 "EO" := by
  have b : Path 102100214 2 76575161 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (i z) = 102100214+2^2*(28311552*z) by unfold X i; omega,
      show S z = 76575161+3^1*(28311552*z) by unfold S; omega]
  exact liftPath b (28311552*z)

theorem toPivot (z : Nat) : Path (S z) 20 (X (v z)) 12 7237079
    "OEOOEOEEEEOOOOOOOOEE" := by
  have b : Path 76575161 20 38809955 12 7237079 "OEOOEOEEEEOOOOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show S z = 76575161+2^20*(81*z) by unfold S; omega,
      show X (v z) = 38809955+3^12*(81*z) by unfold X v; omega]
  exact liftPath b (81*z)

theorem right (z : Nat) : Path (Y (i z)) 22 (Y (v z)) 13 275300744
    "EEEOEEEEEOOOOOOOOOOOEO" := by
  have b : Path 918901928 22 349289597 13 275300744 "EEEOEEEEEOOOOOOOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (i z) = 918901928+2^22*(243*z) by unfold Y i; omega,
      show Y (v z) = 349289597+3^13*(243*z) by unfold Y v; omega]
  exact liftPath b (243*z)

theorem returnX (z : Nat) : Path (X (a (t z))) 12 (Y (v z)) 11 176123
    "OOOOOOOOOOEO" := by
  have b : Path 8076287 12 349289597 11 176123 "OOOOOOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (a (t z)) = 8076287+2^12*(2187*z) by unfold X a t; omega,
      show Y (v z) = 349289597+3^11*(2187*z) by unfold Y v; omega]
  exact liftPath b (2187*z)

theorem returnY (z : Nat) : Path (Y (w (t z))) 13 (Y (a (t z))) 4 5080
    "EEEOEEEEOOOEE" := py (t z)

theorem eligible (z : Nat) :
    0 < i z ∧ i z < w (t z) ∧ LowRank (i z) ∧ Eligible0 (i z) ∧ i z % 73728 ≠ 63484 := by
  have price : 0 < i z ∧ i z < w (t z) := by unfold i w t; omega
  have ar : (i z+2) % 4 = 2 := by unfold i; omega
  refine ⟨price.1,price.2,⟨1,(i z+2)/2,by decide,by omega,by omega⟩,⟨?_,?_,?_⟩,?_⟩
  · rintro ⟨n,hn⟩; unfold i at hn; omega
  · rintro ⟨n,hn⟩; unfold i at hn; omega
  · rintro (⟨x,k,c,hi,he,hp⟩ | ⟨x,k,c,hi,he,hp⟩)
    · have hx : (9*x+1)%64=56 := by unfold i at hi; omega
      match k with
      | 0 => simp at he hp; omega
      | 1 => simp at he hp; omega
      | k+2 =>
        have hd : 32 ∣ 9*x+1 := by
          rw [he,Nat.pow_add]
          exact ⟨4^k*c, by change 2 * (4^k * 16) * c = (2*16)*(4^k*c); ac_rfl⟩
        obtain ⟨n,hn⟩ := hd
        omega
    · unfold i at hi; omega
  · unfold i; omega

theorem eligibleReturn (z : Nat) :
    0 < a (t z) ∧ a (t z) < w (t z) ∧ LowRank (a (t z)) ∧ Eligible0 (a (t z)) ∧
    a (t z) % 73728 ≠ 63484 := by
  obtain ⟨p,h,o,_,_⟩ := historical z
  obtain ⟨lt,rk,el⟩ := Base0Orders10To12.aBase _ 10 _ p (by decide) (by decide) h o
  exact ⟨by unfold a; omega,lt,rk,el,by unfold a t; omega⟩

theorem two_links (z : Nat) (hi : Transfer (i z)) (ha : Transfer (a (t z))) :
    Transfer (w (t z)) := by
  intro hx
  have vx : Converges (X (v z)) := by
    simpa only [(origin z).1] using (converges_shift _ 25).mpr hx
  have hs : Converges (S z) := (converges_shift _ 20).mp (by rwa [(toPivot z).1])
  have ix : Converges (X (i z)) := (converges_shift _ 2).mp (by rwa [(fromAux z).1])
  have vy : Converges (Y (v z)) := by
    simpa only [(right z).1] using (converges_shift _ 22).mpr (hi ix)
  have ax : Converges (X (a (t z))) := (converges_shift _ 12).mp (by rwa [(returnX z).1])
  exact (converges_shift _ 13).mp (by rw [(returnY z).1]; exact ha ax)

theorem underIH (z : Nat) (ih : LocalIH (t z)) : Transfer (w (t z)) := by
  obtain ⟨_,h,r,e,_⟩ := eligible z
  obtain ⟨_,g,s,f,_⟩ := eligibleReturn z
  exact two_links z (ih _ h r e) (ih _ g s f)

theorem transfer (base : Outside) (z : Nat) : Transfer (w (t z)) := by
  obtain ⟨_,_,r,e,o⟩ := eligible z
  obtain ⟨_,_,s,f,p⟩ := eligibleReturn z
  exact two_links z (base _ r e o) (base _ s f p)
end Base0Phase103
