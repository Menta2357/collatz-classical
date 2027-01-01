import K2LongSource
import K2D12LowResidual

namespace K2LongLowResidual
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Variable620 TerrasClock
def U (h : Nat) := 1887906673784+2348273369088*h
def p (h : Nat) := 99557578500+123834728448*h
def q (h : Nat) := 298672735498+371504185344*h
def v (h : Nat) := 106314660243+132239526912*h
def meet (h : Nat) := 42000853430+52242776064*h

theorem origin (h : Nat) : LowRank (U h) ∧ Eligible65 (U h) := by
  rw [show U h=308+324*(5826872449+7247757312*h) by unfold U; omega]
  exact rankOne65Eligible _

theorem labelIdentities (h : Nat) : Y (v h)=K2LongSource.L h ∧
    Y (U h)=K2DoubleShadow46.y (K2LongSource.u h) := by
  unfold Y v U K2LongSource.L K2DoubleShadow46.x K2DoubleShadow46.y K2LongSource.u; omega

theorem pBase (h : Nat) : p h<U h ∧ LowRank (p h) ∧ Eligible0 (p h) := by
  have three : (p h+1)%3=1 := by unfold p; omega
  have eight : (p h+1)%8=5 := by unfold p; omega
  refine ⟨by unfold p U; omega,⟨1,49778789251+61917364224*h,by decide,by omega,by unfold p; omega⟩,?_,?_,?_⟩
  · rintro ⟨m,hm⟩; omega
  · rintro ⟨m,hm⟩; omega
  · rintro (⟨a,k,c,e,res,phase⟩ | ⟨a,k,c,e,res,phase⟩)
    · have t : (9*a+1)%16=10 := by unfold p at e; omega
      cases k with
      | zero => simp at res phase; omega
      | succ k =>
        rw [Nat.pow_succ] at res
        have eq : 2*(4^k*4)*c=8*(4^k*c) := by rw [show 8=2*4 by decide]; ac_rfl
        rw [eq] at res; omega
    · omega

theorem qBase (h : Nat) : q h<U h ∧ LowRank (q h) ∧ Eligible0 (q h) := by
  have three : (q h+1)%3=2 := by unfold q; omega
  have eight : (q h+1)%8=3 := by unfold q; omega
  refine ⟨by unfold q U; omega,⟨2,74668183875+92876046336*h,by decide,by omega,by unfold q; omega⟩,?_,?_,?_⟩
  · rintro ⟨m,hm⟩; omega
  · rintro ⟨m,hm⟩; omega
  · rintro (⟨a,k,c,e,res,phase⟩ | ⟨a,k,c,e,res,phase⟩)
    · omega
    · omega

theorem vBase (h : Nat) : v h<U h ∧ LowRank (v h) ∧ Eligible0 (v h) := by
  have three : (v h+1)%3=1 := by unfold v; omega
  have eight : (v h+1)%8=4 := by unfold v; omega
  refine ⟨by unfold v U; omega,⟨0,106314660245+132239526912*h,by decide,by omega,by unfold v; omega⟩,?_,?_,?_⟩
  · rintro ⟨m,hm⟩; omega
  · rintro ⟨m,hm⟩; omega
  · rintro (⟨a,k,c,e,res,phase⟩ | ⟨a,k,c,e,res,phase⟩)
    · omega
    · omega

theorem first (h : Nat) : Path (X (U h)) 9 (X (p h)) 3 466 "EOEEEEOEO" := by
  have base : Path 5663720021354 9 298672735502 3 466 "EOEEEEOEO" := by unfold Path; decide +kernel
  rw [show X (U h)=5663720021354+2^9*(13759414272*h) by unfold X U; omega,
      show X (p h)=298672735502+3^3*(13759414272*h) by unfold X p; omega]
  exact liftPath base _

theorem second (h : Nat) : Path (Y (p h)) 6 (meet h) 0 0 "EEEEEE" := by
  have base : Path 2688054619520 6 42000853430 0 0 "EEEEEE" := by unfold Path; decide +kernel
  rw [show Y (p h)=2688054619520+2^6*(52242776064*h) by unfold Y p; omega,
      show meet h=42000853430+3^0*(52242776064*h) by unfold  meet; omega]
  exact liftPath base _

theorem third (h : Nat) : Path (X (q h)) 6 (meet h) 1 32 "EEEEEO" := by
  have base : Path 896018206496 6 42000853430 1 32 "EEEEEO" := by unfold Path; decide +kernel
  rw [show X (q h)=896018206496+2^6*(17414258688*h) by unfold X q; omega,
      show meet h=42000853430+3^1*(17414258688*h) by unfold  meet; omega]
  exact liftPath base _

theorem fourth (h : Nat) : Path (Y (q h)) 11 (X (v h)) 4 1342 "EOEOEEOEEEO" := by
  have base : Path 8064163858466 11 318943980731 4 1342 "EOEOEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (q h)=8064163858466+2^11*(4897760256*h) by unfold Y q; omega,
      show X (v h)=318943980731+3^4*(4897760256*h) by unfold X v; omega]
  exact liftPath base _

theorem source (h : Nat) (hx : Converges (X (U h))) (hp : Transfer (p h))
    (hq : Transfer (q h)) (hv : Transfer (v h)) : Converges (K2LongSource.L h) := by
  have a := (converges_shift _ 9).mpr hx
  rw [(first h).1] at a
  have b := (converges_shift _ 6).mpr (hp a)
  rw [(second h).1,← (third h).1] at b
  have c := (converges_shift _ 11).mpr (hq ((converges_shift _ 6).mp b))
  rw [(fourth h).1] at c
  rw [← (labelIdentities h).1]; exact hv c

theorem transferLocal (h : Nat)
    (ih : ∀ i, i<U h → LowRank i → Eligible0 i → Transfer i) : Transfer (U h) := by
  intro hx
  obtain ⟨a,b,c⟩ := pBase h
  obtain ⟨d,e,f⟩ := qBase h
  obtain ⟨g,j,k⟩ := vBase h
  rw [(labelIdentities h).2]
  exact K2LongSource.convergence h (source h hx (ih _ a b c) (ih _ d e f) (ih _ g j k))

def Remaining65 : Prop := ∀ i, LowRank i → Eligible65 i →
    (¬ ∃ s, i=K2Transfer16.u s) → (¬ ∃ h, i=K2D12LowResidual.u h) →
    (¬ ∃ h, i=U h) → Transfer i

theorem disjoint (h : Nat) :
    (¬ ∃ s, U h=K2Transfer16.u s) ∧ (¬ ∃ s, U h=K2D12LowResidual.u s) := by
  constructor
  · rintro ⟨s,e⟩; unfold U K2Transfer16.u at e; omega
  · rintro ⟨s,e⟩; rw [K2D12LowResidual.u_value] at e; unfold U at e; omega

theorem equivalence : (∀ n : Nat, 0<n → Converges n) ↔ (LowResidual0 ∧ Remaining65) := by
  rw [K2D12LowResidual.convergence_iff_remaining]
  constructor
  · rintro ⟨b,r⟩
    exact ⟨b,fun i lr e n d _ => r i lr e n d⟩
  · rintro ⟨b,r⟩
    refine ⟨b,?_⟩
    intro i lr e n d
    by_cases g : ∃ h, i=U h
    · obtain ⟨h,rfl⟩ := g
      exact transferLocal h (fun j _ => b j)
    · exact r i lr e n d g
end K2LongLowResidual
