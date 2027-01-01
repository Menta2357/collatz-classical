import Shadow1175DifferenceFourSelectorV2
import ShadowMacroSymm

namespace Shadow1175DifferenceFourAdaptiveV3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow1175DifferenceFourSelectorV2 (param index)
open Shadow1175Inverse1607 (z)
open Shadow1175Cut19BarrierV2 (root)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Guard (w : Nat) : Prop :=
  ∃ h b : Nat, 13≤h ∧ 27*param w+30=2^(h+3)*b ∧ (3^h*b)%4=3

theorem inverse (p : Nat) (g : ReverseAdaptiveQ64.Guard p) :
    Converges (8*p) → Converges (8*p+4) := by
  have l := shift_meet ⟨0,8⟩ 3 ⟨0,1⟩ 0 (by decide +kernel) p
  have r := shift_meet ⟨2,3⟩ 0 ⟨4,8⟩ 3 (by decide +kernel) p
  dsimp [Prog.at] at l r
  simp only [Nat.zero_add,Nat.one_mul] at l
  rw [show 2+3*p=3*p+2 by omega,show 4+8*p=8*p+4 by omega] at r
  exact fun h => r (ShadowMacroSymm.adaptiveRule p g (l h))

theorem transfer (w : Nat) (g : Guard w) : Transfer (index w) := by
  obtain ⟨h,b,_,e,m⟩ := g
  have hb : 0<b := by
    by_cases hz : b=0
    · simp [hz] at m
    · omega
  have pos : 0<2^h*b := Nat.mul_pos (Nat.pow_pos (by decide)) hb
  let p:=2^h*b-1
  have hp : p+1=2^h*b := by dsimp [p]; omega
  have power : 2^(h+3)*b=8*(2^h*b) := by
    simp [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [power,←hp] at e
  have l := Shadow1175DifferenceFour.differenceFour (param w)
  have L : 27*param w+22=8*p := by omega
  have R : 27*param w+26=8*p+4 := by omega
  have eq : z.at (8*w)=8*param w+7 := by
    dsimp [z,Prog.at,param]
    omega
  have bridge : Converges (3*z.at (8*w)-2) → Converges (z.at (8*w)) := by
    rw [eq]
    intro H
    have H' := (converges_shift _ 3).mpr H
    rw [l.1,L] at H'
    have G : ReverseAdaptiveQ64.Guard p := ⟨h,b,hp,Or.inl m⟩
    apply (converges_shift _ 3).mp
    rw [l.2,R]
    exact inverse p G H'
  have I : root.at (65536*(8*w))=index w := by
    dsimp [root,Prog.at,index]
    omega
  rw [←I]
  exact Shadow1175DifferenceFourProgression.bridge _ bridge

private theorem largeShape (w : Nat) (g : Guard w) :
    ∃ c : Nat, 0<c ∧ 27*param w+30=65536*c := by
  obtain ⟨h,b,hh,e,m⟩ := g
  have hp : h=13+(h-13) := by omega
  rw [hp,show 13+(h-13)+3=(h-13)+16 by omega,Nat.pow_add] at e
  have e' : 27*param w+30=65536*(2^(h-13)*b) := by
    rw [e]
    change 2^(h-13)*65536*b=65536*(2^(h-13)*b)
    ac_rfl
  exact ⟨_,by omega,e'⟩

theorem outsideSelector (w : Nat) (g : Guard w) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard w := by
  intro old
  have H := Shadow1175DifferenceFourSelectorV2.cutMeet w old
  obtain ⟨c,pc,eq⟩ := largeShape w g
  have l := meet_sound ⟨65528,65536⟩ 16 ⟨1594322,1594323⟩ 0 (by decide +kernel) (c-1)
  have r := meet_sound ⟨65532,65536⟩ 16 ⟨4782968,4782969⟩ 0 (by decide +kernel) (c-1)
  change orbit (65528+65536*(c-1)) 16=1594322+1594323*(c-1) at l
  change orbit (65532+65536*(c-1)) 16=4782968+4782969*(c-1) at r
  rw [show 27*param w+22=65528+65536*(c-1) by omega,
    show 27*param w+26=65532+65536*(c-1) by omega,l,r] at H
  omega

theorem zeroVeto : ¬Guard 0 := by
  intro g
  obtain ⟨c,_,e⟩ := largeShape _ g
  change 198466014702=65536*c at e
  omega

theorem outside80 (w : Nat) (g : Guard w) : w%16384≠10 := by
  intro h
  obtain ⟨c,_,e⟩ := largeShape _ g
  have E : 198466014702+1350851717672992089*w=65536*c := by
    dsimp [param] at e
    omega
  have H := congrArg (fun x : Nat => x%16384) E
  change (198466014702+1350851717672992089*w)%16384=(65536*c)%16384 at H
  rw [Nat.add_mod,Nat.mul_mod _ w,h,Nat.mul_mod 65536 c] at H
  simp at H

theorem witness13 (q : Nat) : Guard (124514+262144*q) := by
  refine ⟨13, 2566527569191488693+5403406870691968356*q, by decide,?_,?_⟩
  · dsimp [param]
    omega
  · omega

end Shadow1175DifferenceFourAdaptiveV3
