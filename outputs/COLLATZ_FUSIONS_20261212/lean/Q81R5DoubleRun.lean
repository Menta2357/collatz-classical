import Q81R5PartitionCofactor5
namespace CollatzCharacterBridge.Q81R5DoubleRun
open Q81R5Historical StagedCylinder A2SecondSwitchWordCompiler A2CertifiedLanding
def k (s : Nat) := 24702977+2^25*s
def m (s : Nat) := 13659266656059857384130949987603624093061412946251+18553590746352407917312600671562365817275870792036*s
def Z (s : Nat) := 20488899984089786076196424981405436139592119419377+27830386119528611875968901007343548725913806188054*s
def word : List Nat := [1,1,3,2,4,2,1,2,1,2,1,2,3]
theorem linkage (s : Nat) : k s=1+128*(192992+2^18*s) := by unfold k; omega
theorem outside (s : Nat) :
    ¬ Q81R5Partition123.Covered123 (k s) ∧ ¬ Q81R5PartitionCofactor5.Covered5 (k s) := by
  unfold Q81R5Partition123.Covered123 Q81R5PartitionCofactor5.Covered5 k
  omega
theorem margin (s : Nat) : N (k s)-m s=3556196037269691515318166518504307337772014619444+
    4830435450942038773946356651898162497219049895580*s := by unfold N k m; omega
theorem tail (s : Nat) : Segment (Y (k s)) (Z s) 13 25 37929835 := by
  have book : 2^total word*Z s=3^word.length*Y (k s)+cost word := by
    change 2^25*Z s=3^13*Y (k s)+37929835
    unfold Z Y k
    omega
  exact compile_word word (by unfold Y k; omega) (phases (k s)).2.2
    (by unfold Z; omega) (by unfold Z; omega) (by simp [word,ValWord]) book
theorem whole (s : Nat) : Segment (N (k s)) (Z s) 103 163
    137837437802615734750517204403088826134489452563851 :=
  compose (history (k s)).2 (tail s)
theorem small (s : Nat) : Segment (m s) (Z s) 1 1 1 := by
  have book : 2^total [1]*Z s=3^([1] : List Nat).length*m s+cost [1] := by
    change 2*Z s=3*m s+1
    unfold Z m
    omega
  exact compile_word [1] (by unfold m; omega) (by unfold m; omega)
    (by unfold Z; omega) (by unfold Z; omega) (by simp [ValWord]) book
theorem paid (s : Nat) : PaidMeeting (N (k s)) :=
  ⟨m s,Z s,103,163,_,1,1,1,by unfold m; omega,by unfold m; omega,
    by unfold N k m; omega,by unfold Z; omega,by unfold Z; omega,whole s,small s⟩
end CollatzCharacterBridge.Q81R5DoubleRun
