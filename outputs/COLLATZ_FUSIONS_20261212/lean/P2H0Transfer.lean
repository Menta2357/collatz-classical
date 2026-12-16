import DescensoPosterior
import Base0Early620
namespace P2H0Transfer
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Early620 Base0Variable620
def t (s : Nat) := 115313112192+2^37*s
def u (s : Nat) := 1224259939539830783+1459166279268040704*s
def a (s : Nat) := 186354611358111364+222111625233825792*s
def w (s : Nat) := 36810787428762738+43873901280755712*s
theorem historical (s : Nat) : u s=DescensoPosterior.originalIndex (t s) := by
  unfold u t DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega
theorem prices (s : Nat) : a s<u s ∧ w s<u s := by unfold a w u; omega
theorem aBase (s : Nat) : LowRank (a s) ∧ Eligible0 (a s) := by
  have facts : a s%4=0 ∧ (a s+1)%3=2 ∧ (a s+1)%8192=5765 := by unfold a; omega
  refine ⟨⟨1,93177305679055683+111055812616912896*s,by decide,by omega,by unfold a; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨i,k,c,f,res,phase⟩ | ⟨i,k,c,f,_,_⟩)
    · unfold a at f
      cases k with
      | zero => simp at res phase; omega
      | succ k =>
        have eq : 2*4^(k+1)*c=8*(4^k*c) := by rw [Nat.pow_succ]; change 2*(4^k*4)*c=(2*4)*(4^k*c); ac_rfl
        rw [eq] at res
        omega
    · omega
theorem wBase (s : Nat) : LowRank (w s) ∧ Eligible0 (w s) := by
  have facts : w s%4=2 ∧ (w s+1)%3=1 ∧ (w s+1)%8192=1139 := by unfold w; omega
  refine ⟨⟨2,9202696857190685+10968475320188928*s,by decide,by omega,by unfold w; omega⟩,?_,?_,?_⟩
  · rintro ⟨k,f⟩; omega
  · rintro ⟨k,f⟩; omega
  · rintro (⟨i,k,c,f,_,_⟩ | ⟨i,k,c,f,_,_⟩) <;> omega
theorem Xu (s : Nat) : Path (X (u s)) 36 (559063834074334094+666334875701477376*s) 21 15307786931 "OOOOOOOOOOOEEEOOEOOEEOOEOOOEEEEOEEEE" := by
  have base : Path 3672779818619492351 36 559063834074334094 21 15307786931 "OOOOOOOOOOOEEEOOEOOEEOOEOOOEEEEOEEEE" := by unfold Path; decide +kernel
  rw [show X (u s)=3672779818619492351+2^36*(63700992*s) by unfold X u; omega,
      show 559063834074334094+666334875701477376*s=559063834074334094+3^21*(63700992*s) by omega]
  exact liftPath base _
theorem XuTarget (s : Nat) : TerrasClock.orbit (X (u s)) 36=X (a s) := by
  rw [( Xu s).1]
  unfold X a
  omega
theorem Ya (s : Nat) : Path (Y (a s)) 18 (518236204834226+617673396283947*s) 3 155648 "EEEEEEEEEEEEEOOOEE" := by
  have base : Path 5031574506669006848 18 518236204834226 3 155648 "EEEEEEEEEEEEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (a s)=5031574506669006848+2^18*(22876792454961*s) by unfold Y a; omega,
      show 518236204834226+617673396283947*s=518236204834226+3^3*(22876792454961*s) by omega]
  exact liftPath base _
theorem Xw (s : Nat) : Path (X (w s)) 22 (518236204834226+617673396283947*s) 9 2493176 "EEEOOEOEOEOOOOEEEEEEEO" := by
  have base : Path 110432362286288216 22 518236204834226 9 2493176 "EEEOOEOEOEOOOOEEEEEEEO" := by unfold Path; decide +kernel
  rw [show X (w s)=110432362286288216+2^22*(31381059609*s) by unfold X w; omega,
      show 518236204834226+617673396283947*s=518236204834226+3^9*(31381059609*s) by omega]
  exact liftPath base _
theorem Yu (s : Nat) : Path (Y (u s)) 32 (993891260576593946+1184595334580404224*s) 17 6214770773 "OEOOEOOEOOEEEOOEEOOOEEEOEEOOOOEE" := by
  have base : Path 33055018367575431161 32 993891260576593946 17 6214770773 "OEOOEOOEOOEEEOOEEOOOEEEOEEOOOOEE" := by unfold Path; decide +kernel
  rw [show Y (u s)=33055018367575431161+2^32*(9172942848*s) by unfold Y u; omega,
      show 993891260576593946+1184595334580404224*s=993891260576593946+3^17*(9172942848*s) by omega]
  exact liftPath base _
theorem YuTarget (s : Nat) : TerrasClock.orbit (Y (u s)) 32=Y (w s) := by
  rw [( Yu s).1]
  unfold Y w
  omega
theorem transfer (s : Nat) (low : LowResidual0) : Transfer (u s) := by
  intro hx
  have xa := (converges_shift _ 36).mpr hx
  rw [XuTarget] at xa
  have meet := (converges_shift _ 18).mpr (low _ (aBase s).1 (aBase s).2 xa)
  rw [(Ya s).1,← (Xw s).1] at meet
  have yw := low _ (wBase s).1 (wBase s).2 ((converges_shift _ 22).mp meet)
  exact (converges_shift _ 32).mp (by rwa [YuTarget])
end P2H0Transfer

