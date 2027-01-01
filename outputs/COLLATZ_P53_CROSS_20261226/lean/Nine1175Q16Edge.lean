import Nine1175ChainFinish
import Nine1175Q8Fresh

namespace Nine1175Q16Edge
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Nine1175Chain (ChainGuard StepGuard)

private theorem goodMod {r : Nat} (g : ReverseQ64.GoodQ r) : r%4=2 := by
  obtain ⟨u,n,d,eq,_,_⟩ := g
  omega

private theorem twoApart {B C : Nat} (eq : C=9*B+4)
    (even : B%2=0) (first : StepGuard B) (second : StepGuard C) : False := by
  have evenC : C%2=0 := by omega
  have p := goodMod (first even)
  have q := goodMod (second evenC)
  omega

private theorem noThree {s n : Nat} (hn : 3≤n) (odd : s%4=3)
    (g : ChainGuard s n) : False := by
  obtain ⟨B,hB,gB⟩ := g 0 (by omega)
  obtain ⟨C,hC,gC⟩ := g 2 (by omega)
  change 27*s=2*B+1 at hB
  change 243*s=2*C+1 at hC
  exact twoApart (by omega) (by omega) gB gC

theorem noHigh {s h : Nat} (hh : 5≤h) (odd : s%2=1)
    (g : ChainGuard s (h-1)) : False := by
  by_cases phase : s%4=3
  · exact noThree (by omega) phase g
  · obtain ⟨B,hB,gB⟩ := g 1 (by omega)
    obtain ⟨C,hC,gC⟩ := g 3 (by omega)
    change 81*s=2*B+1 at hB
    change 729*s=2*C+1 at hC
    exact twoApart (by omega) (by omega) gB gC

theorem heightFourPhase {s : Nat} (odd : s%2=1) (g : ChainGuard s 3) :
    s%4=1 := by
  by_cases phase : s%4=3
  · exact (noThree (by decide) phase g).elim
  · omega

def k (n : Nat) := 711216+1048576*n
def s (n : Nat) := 60046741362870079566761+88529418169417209544704*n
def v (n : Nat) := 3752921335179379972922+5533088635588575596544*n
def r (n : Nat) := 303986628149529777806727+448180179482674623320064*n
def u (n : Nat) := 916240560346528313+1350851717672992089*n

theorem sampleChain (n : Nat) : ChainGuard (s n) 3 := by
  intro j hj
  have c : j=0 ∨ j=1 ∨ j=2 := by omega
  have se : s n=9+16*v n := by dsimp [s,v]; omega
  rcases c with rfl|rfl|rfl
  · refine ⟨121+216*v n,?_,?_⟩
    · change 27*s n=2*(121+216*v n)+1
      omega
    · intro even
      omega
  · refine ⟨364+648*v n,?_,?_⟩
    · change 81*s n=2*(364+648*v n)+1
      omega
    · intro _
      have e : (364+648*v n)/2=182+324*v n := by omega
      rw [e]
      refine ⟨r n,0,1+3*r n,?_,?_,?_⟩
      · dsimp [r,v]; omega
      · simp
      · unfold ReverseQ64.Terminal
        have m : (1+3*r n)%64=22 := by dsimp [r]; omega
        omega
  · refine ⟨1093+1944*v n,?_,?_⟩
    · change 243*s n=2*(1093+1944*v n)+1
      omega
    · intro even
      omega

theorem samplePay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) := by
  have se : s n=45993+65536*u n := by dsimp [s,u]; omega
  have pos : 0<s n := by omega
  have qe : Nine1175Fast.q (k n)=2^4*s n := by
    change Nine1175Fast.q (k n)=16*s n
    dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k,s]
    omega
  have meet : Nine1175Q4Port.Meet (s n) := by
    rw [se]
    exact Nine1175Q8H3.physicalMeet (u n)
  exact Nine1175Chain.pay (k n) 4 (s n) (by decide) pos qe (sampleChain n) meet

theorem kResidue (n : Nat) : k n%65536=55856 := by dsimp [k]; omega

theorem wResidue (n : Nat) : Nine1175Fast.w (k n)%65536=41734 := by
  dsimp [Nine1175Fast.w,Shadow1175InverseNineV2.w,k]
  omega

theorem outsideNine16 (n : Nat) : ¬Shadow1175InverseNineV2.Guard (k n) := by
  unfold Shadow1175InverseNineV2.Guard
  rw [kResidue]
  decide +kernel

theorem outsideFour16 (n : Nat) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k n)) := by
  unfold Shadow1175DifferenceFourSelectorV2.Guard
  rw [wResidue]
  decide +kernel

theorem qPhase (n : Nat) : Nine1175Fast.q (k n)%32=16 := by
  dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k]
  omega

end Nine1175Q16Edge
