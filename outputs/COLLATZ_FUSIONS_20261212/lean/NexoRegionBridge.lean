import CoberturaV4Kernel

namespace CollatzCharacterBridge.NexoRegionBridge

open CoberturaV4Kernel (X Y C IH)
open CoberturaInverted (cylinder converges_shift)
open TerrasClock (orbit oddCount additive)

set_option maxHeartbeats 850000

private theorem lifted_book {x base clock increment terminal odds cost : Nat}
    (start : x=base+2^clock*increment)
    (baseTerminal : orbit base clock=terminal)
    (baseOdds : oddCount base clock=odds)
    (baseCost : additive base clock=cost) :
    orbit x clock=terminal+3^odds*increment ∧
      oddCount x clock=odds ∧ additive x clock=cost := by
  obtain ⟨ending,count,charge⟩ := cylinder base clock increment
  exact ⟨start.symm ▸ (by rw [ending,baseTerminal,baseOdds]),
    start.symm ▸ count.trans baseOdds,
    start.symm ▸ charge.trans baseCost⟩

/-- Two physical paths to the same endpoint, with separate shortcut clocks
and additive terms. The left path has word EOOOEOEOEOOEOEEEOEEEE. -/
theorem meeting_books {k : Nat} (positive : 0<k) :
    (orbit (2^21*k-114) 21=3^9*k-1 ∧
      oddCount (2^21*k-114) 21=9 ∧ additive (2^21*k-114) 21=146710) ∧
    (orbit (512*k-1) 9=3^9*k-1 ∧
      oddCount (512*k-1) 9=9 ∧ additive (512*k-1) 9=19171) := by
  have main := lifted_book (x:=2^21*k-114) (base:=2097038) (clock:=21)
    (increment:=k-1) (terminal:=19682) (odds:=9) (cost:=146710)
    (by omega) (by decide) (by decide) (by decide)
  have aux := lifted_book (x:=512*k-1) (base:=511) (clock:=9)
    (increment:=k-1) (terminal:=19682) (odds:=9) (cost:=19171)
    (by omega) (by decide) (by decide) (by decide)
  have endpoint : 19682+3^9*(k-1)=3^9*k-1 := by omega
  exact ⟨⟨main.1.trans endpoint,main.2⟩,⟨aux.1.trans endpoint,aux.2⟩⟩

private theorem target_book {u k : Nat} (positive : 0<k) (shape : u+1=8192*k) :
    orbit u 2=18432*k-1 ∧ oddCount u 2=2 ∧ additive u 2=5 := by
  have h := lifted_book (x:=u) (base:=8191) (clock:=2)
    (increment:=2048*(k-1)) (terminal:=18431) (odds:=2) (cost:=5)
    (by omega) (by decide) (by decide) (by decide)
  exact ⟨h.1.trans (by omega),h.2⟩

/-- The right hand partner runs ten even steps to the state reached
from the actual input in two odd shortcut steps. -/
theorem right_books {u k t : Nat} (positive : 0<k) (shape : u+1=8192*k)
    (label : 3*t+116=256*(u+1)) :
    (orbit u 2=18432*k-1 ∧ oddCount u 2=2 ∧ additive u 2=5) ∧
      orbit (Y t) 10=18432*k-1 ∧ oddCount (Y t) 10=0 ∧ additive (Y t) 10=0 := by
  have scale : Y t=0+2^10*(18432*k-1) := by
    change 27*t+20=0+2^10*(18432*k-1)
    simp only [Nat.zero_add,Nat.reducePow]
    apply Nat.add_right_cancel (m:=1024)
    have restore : 18432*k-1+1=18432*k := Nat.sub_add_cancel (by omega)
    calc
      (27*t+20)+1024 = 18874368*k := by omega
      _ = 1024*(18432*k) := by rw [←Nat.mul_assoc]
      _ = 1024*(18432*k-1+1) := by rw [restore]
      _ = 1024*(18432*k-1)+1024 := by rw [Nat.mul_add,Nat.mul_one]
  have lift := lifted_book (x:=Y t) (base:=0) (clock:=10)
    (increment:=18432*k-1) (terminal:=0) (odds:=0) (cost:=0)
    scale (by decide) (by decide) (by decide)
  refine ⟨target_book positive shape, ?_, lift.2⟩
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] using lift.1

/-- If the strictly cheaper transfer label is available, convergence of
the positive auxiliary input implies convergence of the original input. -/
theorem bridge {v u k : Nat} (ih : IH v) (positive : 0<k) (phase : u%3=1)
    (shape : u+1=8192*k) (price : 256*(u+1)-116<3*v)
    (source : C (512*k-1)) : C u := by
  let t := (256*(u+1)-116)/3
  have label : 3*t+116=256*(u+1) := by dsimp [t]; omega
  have labelLt : t<v := by dsimp [t]; omega
  have xEq : X t=2^21*k-114 := by change 3*t+2=2^21*k-114; omega
  have ⟨main,aux⟩ := meeting_books positive
  have reached := (converges_shift (512*k-1) 9).mpr source
  rw [aux.1,←main.1,←xEq] at reached
  have hx : C (X t) := (converges_shift (X t) 21).mp reached
  have hy : C (Y t) := ih t labelLt hx
  have ⟨original,partner⟩ := right_books positive shape label
  have back := (converges_shift (Y t) 10).mpr hy
  rw [partner.1,←original.1] at back
  exact (converges_shift u 2).mp back

end CollatzCharacterBridge.NexoRegionBridge
