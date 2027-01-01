import Base0Length32
import NexoRegionOddRun

namespace Base0PhaseOneLabel

open CollatzCharacterBridge.CoberturaInverted
open CollatzCharacterBridge.NexoRegionOddRun (oddRun_endpoint)
open TerrasClock

def index (q : Nat) : Nat := 1276+2304*q
def target (q : Nat) : Nat := 404+729*q
def sourceEE (q : Nat) : Nat := 8+16*q
def sourceEO (q : Nat) : Nat := 212+384*q

theorem targetBook (q : Nat) : Base0Length32.Book (Y (index q)) (target q) 8 1 8 := by
  have recover : index q=Base0Length32.phaseTwo (1+3*q) := by
    unfold index Base0Length32.phaseTwo
    omega
  have cut : X (Base0Length32.inverseIndex (1+3*q))=target q := by
    unfold X Base0Length32.inverseIndex target
    omega
  rw [recover,←cut]
  exact (Base0Length32.phaseTwoBooks (1+3*q)).2

private theorem pairEE {n : Nat} (phase : n%4=0) : 4*orbit n 2=n := by
  have even := shortcut_even (x:=n) (by omega)
  have next := shortcut_even (x:=shortcut n) (by omega)
  change 4*shortcut (shortcut n)=n
  omega

private theorem pairEO {n : Nat} (phase : n%4=2) : 4*orbit n 2=3*n+2 := by
  have even := shortcut_even (x:=n) (by omega)
  have next := shortcut_odd (x:=shortcut n) (by omega)
  change 4*shortcut (shortcut n)=3*n+2
  omega

private theorem doubleEven (n m : Nat) (entry : n=4*m) : orbit n 2=m := by
  have cut := pairEE (n:=n) (by omega)
  omega

private theorem oddPower (r b : Nat) (odd : b%2=1) : (3^r*b)%2=1 := by
  induction r with
  | zero => simpa using odd
  | succ r ih =>
    rw [Nat.pow_succ,show 3^r*3*b=3*(3^r*b) by ac_rfl]
    omega

private theorem dyadicFactor (x : Nat) (positive : 0<x) :
    ∃ r b : Nat, b%2=1 ∧ x=2^r*b := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x%2=1
    · exact ⟨0,x,odd,by simp⟩
    · obtain ⟨r,b,hd,eq⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨r+1,b,hd,?_⟩
      calc
        x=2*(x/2) := by omega
        _=2*(2^r*b) := by rw [eq]
        _=2^(r+1)*b := by rw [Nat.pow_succ]; ac_rfl

private theorem originalAfterRun (q r b : Nat) (factor : 15+27*q=2^r*b) :
    orbit (Y (index q)) (8+r)+1=27*(3^r*b) := by
  have entry : target q+1=2^r*(27*b) := by
    rw [show target q+1=27*(15+27*q) by unfold target; omega,factor]
    ac_rfl
  rw [orbit_add,(targetBook q).1]
  rw [show 27*(3^r*b)=3^r*(27*b) by ac_rfl]
  exact oddRun_endpoint entry

private theorem eeAfterRun (q r b : Nat) (factor : 15+27*q=2^r*b) :
    orbit (Y (sourceEE q)) (2+(r+2))+1=9*(3^r*b) := by
  have scaled : 2^(r+2)*b=4*(15+27*q) := by
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide,factor]
    ac_rfl
  have firstCut : orbit (Y (sourceEE q)) 2=4*(15+27*q)-1 := by
    apply doubleEven
    unfold Y sourceEE
    omega
  have entry : (4*(15+27*q)-1)+1=2^(r+2)*b := by omega
  rw [orbit_add,firstCut]
  rw [show 9*(3^r*b)=3^(r+2)*b by
    rw [Nat.pow_add,show (3:Nat)^2=9 by decide]
    ac_rfl]
  exact oddRun_endpoint entry

private theorem eoAfterRun (q r b : Nat) (factor : 15+27*q=2^r*b) :
    orbit (Y (sourceEO q)) (4+(r+3))+1=81*(3^r*b) := by
  have scaled : 2^(r+3)*(3*b)=24*(15+27*q) := by
    rw [Nat.pow_add,show (2:Nat)^3=8 by decide,factor,
      show (24:Nat)=8*3 by decide]
    ac_rfl
  have firstCut : orbit (Y (sourceEO q)) 4=24*(15+27*q)-1 := by
    have first : orbit (Y (sourceEO q)) 2=4*(24*(15+27*q)-1) := by
      apply doubleEven
      unfold Y sourceEO
      omega
    rw [show (4:Nat)=2+2 by decide,orbit_add,first]
    exact doubleEven _ _ rfl
  have entry : (24*(15+27*q)-1)+1=2^(r+3)*(3*b) := by omega
  rw [orbit_add,firstCut]
  rw [show 81*(3^r*b)=3^(r+3)*(3*b) by
    rw [Nat.pow_add,show (3:Nat)^3=27 by decide,show (81:Nat)=27*3 by decide]
    ac_rfl]
  exact oddRun_endpoint entry

theorem meetEE (q r b : Nat) (factor : 15+27*q=2^r*b) (phase : (3^r*b)%4=3) :
    orbit (Y (index q)) (8+r+2)=orbit (Y (sourceEE q)) (2+(r+2)+2) := by
  have original := originalAfterRun q r b factor
  have source := eeAfterRun q r b factor
  rw [orbit_add (Y (index q)) (8+r) 2,orbit_add (Y (sourceEE q)) (2+(r+2)) 2]
  have left := pairEE (n:=orbit (Y (index q)) (8+r)) (by omega)
  have right := pairEO (n:=orbit (Y (sourceEE q)) (2+(r+2))) (by omega)
  omega

theorem meetEO (q r b : Nat) (factor : 15+27*q=2^r*b) (phase : (3^r*b)%4=1) :
    orbit (Y (index q)) (8+r+2)=orbit (Y (sourceEO q)) (4+(r+3)+2) := by
  have original := originalAfterRun q r b factor
  have source := eoAfterRun q r b factor
  rw [orbit_add (Y (index q)) (8+r) 2,orbit_add (Y (sourceEO q)) (4+(r+3)) 2]
  have left := pairEO (n:=orbit (Y (index q)) (8+r)) (by omega)
  have right := pairEE (n:=orbit (Y (sourceEO q)) (4+(r+3))) (by omega)
  omega

theorem convergenceUnderRankOneMinimum (q : Nat)
    (smaller : ∀ v : Nat, v%4=0 → Y v<Y (index q) → Converges (Y v)) :
    Converges (Y (index q)) := by
  obtain ⟨r,b,odd,factor⟩ := dyadicFactor (15+27*q) (by omega)
  have phase := oddPower r b odd
  by_cases branch : (3^r*b)%4=3
  · have known := smaller (sourceEE q) (by unfold sourceEE; omega)
      (by unfold Y sourceEE index; omega)
    apply (converges_shift (Y (index q)) (8+r+2)).mp
    rw [meetEE q r b factor branch]
    exact (converges_shift (Y (sourceEE q)) (2+(r+2)+2)).mpr known
  · have known := smaller (sourceEO q) (by unfold sourceEO; omega)
      (by unfold Y sourceEO index; omega)
    apply (converges_shift (Y (index q)) (8+r+2)).mp
    rw [meetEO q r b factor (by omega)]
    exact (converges_shift (Y (sourceEO q)) (4+(r+3)+2)).mpr known

end Base0PhaseOneLabel
