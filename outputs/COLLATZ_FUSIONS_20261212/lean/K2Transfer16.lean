import Base0Second620
import Base65K2

namespace K2Transfer16
open CollatzCharacterBridge CoberturaV4Kernel TerrasClock

def t (s : Nat) := 16+65536*s
def u (s : Nat) := 9173316728+37572373905408*s
def v (s : Nat) := 8707484238+35664401793024*s
def p (s : Nat) := 967498248+3962711310336*s
def terminal (s : Nat) := 653798729+2677850419968*s

theorem producer (s : Nat) : u s=Base65K2.originalIndex (t s) := by
  have h := Base65K2.inputValue (t s)
  unfold CoberturaInverted.Y t at h
  unfold u t
  omega

theorem indices (s : Nat) : p s<v s ∧ v s<u s ∧ X (v s)=Y (p s) ∧
    (v s+2)%32=16 ∧ (p s+2)%4=2 := by
  unfold p v u X Y CoberturaInverted.X CoberturaInverted.Y
  omega

set_option maxRecDepth 8192 in
theorem yu (s : Nat) : orbit (Y (u s)) 8=Y (v s) ∧
    oddCount (Y (u s)) 8=5 ∧ additive (Y (u s)) 8=908 ∧
    Base0Second620.word (Y (u s)) 8="EEOOOOEO" := by
  have e : Y (u s)=247679551676+2^8*(3962711310336*s) := by unfold Y CoberturaInverted.Y u; omega
  rw [e,Base0Second620.wordCylinder]
  obtain ⟨a,b,c⟩ := CoberturaInverted.cylinder 247679551676 8 (3962711310336*s)
  rw [a,b,c]
  constructor
  · change 235102074446+243*(3962711310336*s)=Y (v s)
    unfold Y CoberturaInverted.Y v
    omega
  · decide +kernel

set_option maxRecDepth 8192 in
theorem xu (s : Nat) : orbit (X (u s)) 26=terminal s ∧
    oddCount (X (u s)) 26=13 ∧ additive (X (u s)) 26=447439778 ∧
    Base0Second620.word (X (u s)) 26="EOEEEEOEOEOOOEOEEEEOOOOOEO" := by
  have e : X (u s)=27519950186+2^26*(1679616*s) := by unfold X CoberturaInverted.X u; omega
  rw [e,Base0Second620.wordCylinder]
  obtain ⟨a,b,c⟩ := CoberturaInverted.cylinder 27519950186 26 (1679616*s)
  rw [a,b,c]
  constructor
  · change 653798729+1594323*(1679616*s)=terminal s
    unfold terminal
    omega
  · decide +kernel

set_option maxRecDepth 8192 in
theorem xp (s : Nat) : orbit (X (p s)) 18=terminal s ∧
    oddCount (X (p s)) 18=10 ∧ additive (X (p s)) 18=1758422 ∧
    Base0Second620.word (X (p s)) 18="EOEEOEEEOOOOOOOOEE" := by
  have e : X (p s)=2902494746+2^18*(45349632*s) := by unfold X CoberturaInverted.X p; omega
  rw [e,Base0Second620.wordCylinder]
  obtain ⟨a,b,c⟩ := CoberturaInverted.cylinder 2902494746 18 (45349632*s)
  rw [a,b,c]
  constructor
  · change 653798729+59049*(45349632*s)=terminal s
    unfold terminal
    omega
  · decide +kernel

theorem edge (s : Nat) (hx : C (X (u s))) (hp : Transfer (p s)) (hv : Transfer (v s)) : C (Y (u s)) := by
  have ht := (CoberturaInverted.converges_shift _ 26).mpr hx
  rw [(xu s).1,← (xp s).1] at ht
  have h := hp ((CoberturaInverted.converges_shift _ 18).mp ht)
  change C (Y (p s)) at h
  rw [← (indices s).2.2.1] at h
  apply (CoberturaInverted.converges_shift _ 8).mp
  rw [(yu s).1]
  exact hv h

theorem underIH (s : Nat) (ih : IH (u s)) : Transfer (u s) := by
  intro hx
  obtain ⟨hp,hv,_⟩ := indices s
  exact edge s hx (ih _ (Nat.lt_trans hp hv)) (ih _ hv)

end K2Transfer16
