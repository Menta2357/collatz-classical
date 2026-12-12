import Base0L14Selector
namespace Base0LongGuardCheck
open Base0Regional574 Base0Orders10To12 Base0Variable620
def Guard (t h p d e : Nat) : Prop :=
  t%1024=620 ∧ B t+1=2^h*d ∧ d%2=1 ∧ sigma (G h d)=p ∧
  pivotIndex h d+1=8192*e ∧ e%2=1 ∧ (3^12*e)%64=1
theorem missing10_1 : Guard 3873945196 10 1 8273748189 552206033 ∧
    (3^12*552206033)%128=65 ∧ 3873945196%4294967296≠1726461548 := by unfold Guard; decide +kernel
theorem missing10_3 : Guard 1413074540 10 3 3017962911 604274129 ∧
    (3^12*604274129)%128=65 ∧ 1413074540%4294967296≠3560558188 := by unfold Guard; decide +kernel
theorem missing11_1 : Guard 6938477164 11 1 7409399199 1483553105 ∧
    (3^12*1483553105)%128=65 ∧ 6938477164%8589934592≠2643509868 := by unfold Guard; decide +kernel
theorem missing11_3 : Guard 2434585196 11 3 2599823157 1561655249 ∧
    (3^12*1561655249)%128=65 ∧ 2434585196%8589934592≠6729552492 := by unfold Guard; decide +kernel
theorem missing12_1 : Guard 391563884 12 1 209069877 125583569 ∧
    (3^12*125583569)%128=65 ∧ 391563884%17179869184≠8981498476 := by unfold Guard; decide +kernel
theorem missing12_3 : Guard 3115592300 12 3 1663525479 2997726929 ∧
    (3^12*2997726929)%128=65 ∧ 3115592300%17179869184≠11705526892 := by unfold Guard; decide +kernel
end Base0LongGuardCheck

