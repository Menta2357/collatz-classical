import ShadowChargeUniform

namespace ShadowChargeUniformReverse
open TerrasClock P53Balance CollatzCharacterBridge.CoberturaInverted
open ShadowChargePrice ShadowChargeChain ShadowChargeUniformLink ShadowChargeUniform
set_option maxHeartbeats 1500000

def ReversePricedRoute (a : Nat) (js : List Nat) : Prop :=
  ∃ D, 0<D ∧ PricedChain a D (X a) (3*D) (Y a) (27*D) js

/-- Only the root orientation is reversed; all leaves still use
    ordinary forward transfers and strictly lower frozen rank. -/
theorem reversePricedRoute (p : Packet) (ps : List Packet)
    (balanced : total ps= -p.charge)
    (base : ∀ j ∈ ps, NewDown p.i j.i) : ReversePricedRoute p.i (ps.map Packet.i) := by
  obtain ⟨G,ok⟩ := enough (6-p.sy) ps
  have P : 0<729*AutoRank.wt weights522 p.i*2^G :=
    Nat.mul_pos (Nat.mul_pos (by decide)
      (by have h : 1≤AutoRank.wt weights522 p.i := AutoRank.baseBound _ _; omega))
      (Nat.pow_pos (by decide))
  obtain ⟨N,B⟩ := ShadowChargeAlgebra.arbitrarilySmall (cost G (6-p.sy) ps) _ P
  let rootSlope := 2^(G+2*N)
  have ex : rootSlope=2^G*4^N := by
    unfold rootSlope
    rw [Nat.pow_add,Nat.pow_mul]
  have budget : cost G (6-p.sy) ps*3^N<729*AutoRank.wt weights522 p.i*rootSlope := by
    rw [ex,← Nat.mul_assoc]
    exact B
  refine ⟨rootSlope,Nat.pow_pos (by decide),?_⟩
  have h := chainAuxPriced p.i rootSlope G N (6-p.sy) ps ok base budget
            (Y p.i) p.l (G+2*N) 3 (X p.i) p.k (G+2*N) 1 p.yHit p.xHit
            (by unfold Packet.sy; omega)
            (by rw [balanced]; unfold Packet.charge Packet.sx Packet.sy; omega)
  simp only [Nat.pow_one] at h
  change PricedChain p.i rootSlope (X p.i) (3*2^(G+2*N)) (Y p.i) (27*2^(G+2*N)) (ps.map Packet.i)
  have eq : (3:Nat)^3=27 := by decide
  rw [← eq, Nat.mul_comm (3^3) (2^(G+2*N)),Nat.mul_comm 3 (2^(G+2*N))]
  exact h

theorem uniformReverse (p : Packet) (ps : List Packet)
    (balanced : total ps= -p.charge) (base : ∀ j ∈ ps, NewDown p.i j.i)
    (modulus : Nat) (hm : 0<modulus) :
    ∃ d : Nat, 0<d ∧ modulus ∣ d ∧ ∀ t,
      (∀ j, NewDown (p.i+d*t) j → Transfer j) →
      (Converges (Y (p.i+d*t)) → Converges (X (p.i+d*t))) := by
  obtain ⟨D,hD,r⟩ := reversePricedRoute p ps balanced base
  obtain ⟨S,hS,_,run⟩ := liftChain r
  let d := D*(S*modulus)
  refine ⟨d,Nat.mul_pos hD (Nat.mul_pos hS hm),?_,?_⟩
  · exact ⟨D*S,by unfold d; ac_rfl⟩
  · intro t pay hy
    have H : Converges (Y p.i+(27*D)*(S*modulus)*t) := by
      rw [← yAffine]; exact hy
    have out := run modulus t pay H
    rw [← xAffine] at out
    exact out

end ShadowChargeUniformReverse
