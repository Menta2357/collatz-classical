import Shadow1175DifferenceFourAdaptiveV3

namespace Shadow1175DifferenceFourMinus
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Shadow1175DifferenceFourSelectorV2 (param index)
open Shadow1175Inverse1607 (z)
open Shadow1175Cut19BarrierV2 (root)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Guard (w : Nat) : Prop :=
  ∃ h b : Nat, 27*param w+26=8*(1+4^h*b) ∧ ReverseQ64.Terminal (3^h*b)

theorem inverse (p : Nat) (pos : 0<p) (g : ForwardQ64.MinusGuard p) :
    Converges (8*p-4) → Converges (8*p) := by
  have l := shift_meet ⟨4,8⟩ 3 ⟨2,3⟩ 0 (by decide +kernel) (p-1)
  have r := shift_meet ⟨0,1⟩ 0 ⟨0,8⟩ 3 (by decide +kernel) p
  dsimp [Prog.at] at l r
  rw [show 4+8*(p-1)=8*p-4 by omega,show 2+3*(p-1)=3*p-1 by omega] at l
  simp only [Nat.zero_add,Nat.one_mul] at r
  exact fun H => r (ShadowMacroSymm.minus p g (l H))

theorem transfer (w : Nat) (g : Guard w) : Transfer (index w) := by
  obtain ⟨h,b,e,m⟩ := g
  let p:=1+4^h*b
  have L : 27*param w+22=8*p-4 := by dsimp [p]; omega
  have R : 27*param w+26=8*p := e
  have eq : z.at (8*w)=8*param w+7 := by
    dsimp [z,Prog.at,param]
    omega
  obtain ⟨hl,hr⟩ := Shadow1175DifferenceFour.differenceFour (param w)
  have bridge : Converges (3*z.at (8*w)-2) → Converges (z.at (8*w)) := by
    rw [eq]
    intro H
    have H' := (converges_shift _ 3).mpr H
    rw [hl,L] at H'
    apply (converges_shift _ 3).mp
    rw [hr,R]
    exact inverse p (by dsimp [p]; omega) ⟨h,b,rfl,m⟩ H'
  have I : root.at (65536*(8*w))=index w := by
    dsimp [root,Prog.at,index]
    omega
  rw [←I]
  exact Shadow1175DifferenceFourProgression.bridge _ bridge

private theorem multipleEight (w : Nat) (g : Guard w) :
    (27*param w+26)%8=0 := by
  obtain ⟨h,b,e,_⟩ := g
  rw [e]
  omega

theorem outsideAdaptive (w : Nat) (g : Guard w) :
    ¬Shadow1175DifferenceFourAdaptiveV3.Guard w := by
  intro old
  obtain ⟨h,b,_,e,_⟩ := old
  have E : 27*param w+30=8*(2^h*b) := by
    rw [e,Nat.pow_add]
    change 2^h*8*b=8*(2^h*b)
    ac_rfl
  have hh := multipleEight w g
  omega

theorem outside80 (w : Nat) (g : Guard w) : w%16384≠10 := by
  intro h
  have H := multipleEight w g
  dsimp [param] at H
  omega

theorem zeroVeto : ¬Guard 0 := by
  intro g
  have H := multipleEight 0 g
  change 198466014698%8=0 at H
  omega

theorem tallOutsideSelector (w h b : Nat) (hh : 7≤h)
    (e : 27*param w+26=8*(1+4^h*b)) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard w := by
  intro old
  have H := Shadow1175DifferenceFourSelectorV2.cutMeet w old
  let c:=4^(h-7)*b
  have hc : 27*param w+26=8+131072*c := by
    rw [e,show 4^h=4^(h-7)*4^7 by rw [←Nat.pow_add,show h-7+7=h by omega]]
    dsimp [c]
    change 8*(1+4^(h-7)*16384*b)=8+131072*(4^(h-7)*b)
    rw [Nat.mul_comm (4^(h-7)) 16384,Nat.mul_assoc 16384]
    omega
  have l := meet_sound ⟨4,131072⟩ 16 ⟨1,4374⟩ 0 (by decide +kernel) c
  have r := meet_sound ⟨8,131072⟩ 16 ⟨2,4374⟩ 0 (by decide +kernel) c
  change orbit (4+131072*c) 16=1+4374*c at l
  change orbit (8+131072*c) 16=2+4374*c at r
  rw [show 27*param w+22=4+131072*c by omega,hc,l,r] at H
  omega

theorem sample7 (q : Nat) :
    Guard (2009422+8388608*q) ∧ ¬Shadow1175DifferenceFourSelectorV2.Guard (2009422+8388608*q) := by
  have e : 27*param (2009422+8388608*q)+26=
      8*(1+4^7*(20709466249314098934+86454509931071493696*q)) := by
    dsimp [param]
    omega
  refine ⟨⟨7,_,e,?_⟩,tallOutsideSelector _ 7 _ (by decide) e⟩
  apply Or.inr
  apply Or.inr
  apply Or.inl
  omega
end Shadow1175DifferenceFourMinus
