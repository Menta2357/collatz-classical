import MersenneSecondGate
import MersenneValleyRun
import MersenneValleyLift

namespace MersenneValleyVeto
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add shortcut_even)
open MersenneRankedRun (Run Ordered global_cap)
open MersenneFirstGate (Source)
open MersenneNonminimal (Domain)
open MersenneValleyRun (high_contact rise)
set_option maxHeartbeats 1500000

-- Decimal inputs from MERSENNE_ACTUAL_PROGRESSION_CONSTANTS.json, SHA-256
-- 3be792e621e6e56eabc3a452acb4523f439e1d6521840e36a78e35a86081b767.
def start : Nat :=
  10961094973419721233098682831151838225901305567868211306638503444415583739965352497442316183862212775553539476969559552849804524387646954782596303460008325785790673842620271596198943352850882615093780183395627274369600783532268335469453061818395969416267614029242037568442690830766973136109549208975418362964002750331182855204272111875134101736815031944442642729091154094238618703927739273788496319028186799659408402395819523124112427832110565196755556778714072931042913201812200404190762463115120378814341891371958202673657022
def stride : Nat :=
  12264580461170819383429563618736730060255076223556850883579035504291702030993953509133589023350761545203169336835136257509033076126641877135725505184022955212600473373630171037862182279373290507623321797665595475540612050922781621716737958158728401336327601977429454695852384224658127241674193686860294722433453059994090818324798503356467193894380023924633934955571858344348263768629283608848652111346814339592392075210007744682099021790583846971995822330013355658341540643141611775888375942045703434656406216223050256449356018
def Corridor (m : Nat) : Prop := ∃ z : Nat, m=start+stride*z

theorem corridor_mod {m : Nat} (h : Corridor m) : m%1458=490 := by
  obtain ⟨z,rfl⟩ := h
  have a : start%1458=490 := by unfold start; decide +kernel
  have b : stride%1458=0 := by unfold stride; decide +kernel
  rw [Nat.add_mod,Nat.mul_mod,b,a,zero_mul]
  decide

theorem physical {m i V : Nat} (entry : 9*i+7=2^m) (even : m%2=0)
    (value : 8*V+1=3^(m+2)) : orbit (Y i) (m+3)=V := by
  have w := MersenneSecondGate.second_value entry even
  rw [pow_add (3:Nat) m 2,show (3:Nat)^2=9 by decide,mul_comm (3^m) 9] at value
  have half := shortcut_even (x:=orbit (Y i) (m+2)) (by omega)
  rw [show m+3=m+2+1 by omega,TerrasClock.orbit_succ]
  omega

/-- Neither the time spent in a jump nor the number of jumps is capped.
    The Y path need only observe the single marked value in addition to
    its endpoints. At the source we first grant an unrestricted clock. -/
def Forced (i m V q B A : Nat) : Prop :=
  ∀ (rank : Fin q → Nat → Nat) (c : Fin q) (watch : Nat → Prop)
    (p k d : Nat), Ordered rank → watch (orbit V (3*(8*B^q))) →
    Run rank B watch c V d → Source i p →
    orbit p k=orbit (Y i) (m+3+d) →
    d < 3*(8*B^q) ∧ A*p < orbit p k

theorem witnesses (a cut q B A : Nat) (phase : a=4 ∨ a=16) (b : 1 ≤ B) :
    ∃ m i V, Domain Corridor i m ∧ cut ≤ m ∧ m%1458=a ∧
      V%2=1 ∧ orbit (Y i) (m+3)=V ∧
      B^q*V < orbit V (3*(8*B^q)) ∧ Forced i m V q B A := by
  have bp : 0 < B^q := Nat.pow_pos b
  obtain ⟨m,i,V,u,r,lb,entry,value,odd,eq⟩ :=
    MersenneValleyLift.valley a (cut+8*A) (8*B^q) phase (by omega)
  have out : ¬Corridor m := by
    intro h
    have := corridor_mod h
    omega
  have e := physical entry (by omega) value
  refine ⟨m,i,V,⟨by omega,by omega,out,entry⟩,by omega,r,odd,e,
    MersenneValleyRun.large_peak bp eq,?_⟩
  intro rank c watch p k d ord obs run src meet
  rw [orbit_add (Y i) (m+3) d,e] at meet
  exact high_contact ord b (by omega) value (MersenneOddBudget.source_bound entry src).2
    eq obs run meet

/-- Independent colours, ranks and clocks. The source has no observation
    condition inside a jump. All lower arms are granted as possible terminals. -/
def Stop (i m V q B q' B' : Nat) : Prop :=
  ∀ (rank : Fin q → Nat → Nat) (other : Fin q' → Nat → Nat)
    (c : Fin q) (a : Fin q') (p k d : Nat),
    Ordered rank → Ordered other → Source i p →
    Run rank B (fun _ => True) c V d →
    Run other B' (fun _ => False) a p k →
    orbit p k ≠ orbit (Y i) (m+3+d)

theorem stop_of_forced {i m V q B q' B' : Nat} (b' : 1 ≤ B')
    (forced : Forced i m V q B (B'^q')) : Stop i m V q B q' B' := by
  intro rank other c a p k d ord ord' src y source meet
  have high := (forced rank c (fun _ => True) p k d ord trivial y src meet).2
  exact Nat.not_lt_of_ge (global_cap ord' b' source k (Nat.le_refl _) (Or.inl rfl)) high

theorem both (cut q B q' B' : Nat) (b : 1 ≤ B) (b' : 1 ≤ B') :
    (∃ m i V, Domain Corridor i m ∧ cut ≤ m ∧ m%162=4 ∧
       orbit (Y i) (m+3)=V ∧ Stop i m V q B q' B') ∧
    (∃ m i V, Domain Corridor i m ∧ cut ≤ m ∧ m%18=16 ∧
       orbit (Y i) (m+3)=V ∧ Stop i m V q B q' B') := by
  constructor
  · obtain ⟨m,i,V,d,lb,r,_,e,_,h⟩ := witnesses 4 cut q B (B'^q') (Or.inl rfl) b
    exact ⟨m,i,V,d,lb,by omega,e,stop_of_forced b' h⟩
  · obtain ⟨m,i,V,d,lb,r,_,e,_,h⟩ := witnesses 16 cut q B (B'^q') (Or.inr rfl) b
    exact ⟨m,i,V,d,lb,by omega,e,stop_of_forced b' h⟩

/-- Even an arbitrary clock cannot give a direct paid value on this route. -/
theorem direct {i m V q B : Nat} (forced : Forced i m V q B 1)
    {rank : Fin q → Nat → Nat} {c : Fin q} {d : Nat} (ord : Ordered rank)
    (path : Run rank B (fun _ => True) c V d) :
    ¬Source i (orbit (Y i) (m+3+d)) := by
  intro src
  have h := (forced rank c (fun _ => True) _ 0 d ord trivial path src rfl).2
  simp [orbit] at h

end MersenneValleyVeto
