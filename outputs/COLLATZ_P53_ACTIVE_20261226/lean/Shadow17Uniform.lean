import Shadow17Aux
import Shadow17Active
namespace Shadow17Uniform
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open Shadow17Books (A c)
open Shadow17Suffix (p d b w0)
open Shadow17Aux (E base)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem constants (i : Nat) (hi : i<7) : p i≤4 ∧ w0 i≤6 ∧ (b i=5∨b i=7) := by
  have cases : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst i <;> decide

theorem uniform (root q i u w y : Nat) (hq : 80≤q) (hi : i<7) (hu : 18≤u) (hw : w0 i≤w)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*y)
    (all : ∀ j,newRank j<newRank root→Transfer j) : Transfer root := by
  obtain ⟨hp,_,hb⟩ := constants i hi
  let L := 7*q+i-p i
  have HL : p i+L=7*q+i := by unfold L;omega
  let e := E L (b i) (d i)
  let B := base L (b i)
  let m := 2^e*u-B
  have hB : 5≤B ∧ B≤7 := by
    unfold B base
    split
    · rcases hb with h|h <;> omega
    · split <;> decide
  have U : 18≤2^e*u := by
    have H := Nat.mul_le_mul_right u (show 1≤(2:Nat)^e by exact Nat.pow_pos (by decide))
    simp only [Nat.one_mul] at H
    exact Nat.le_trans hu H
  have hm : 0<m := by unfold m;omega
  have M : m+B=2^e*u := by unfold m;omega
  have de : d i≤e := by unfold e E;omega
  have P : 41+e≤11*q+A i := Shadow17Aux.price q i hq hi
  have bound := Shadow17RegionalAdapter.powers root m (11*q+A i) e u B hB.1 P nform M
  have K : 18≤3^L*u := by
    have H := Nat.mul_le_mul_right u (show 1≤(3:Nat)^L by exact Nat.pow_pos (by decide))
    simp only [Nat.one_mul] at H
    exact Nat.le_trans hu H
  have he : 3^(p i)*(3^L*u)=c i+2^w*y := by rw [←Nat.mul_assoc,←Nat.pow_add,HL,yform]
  have auxbook := Shadow17Aux.aux L (b i) (d i) u hb hu
  change orbit m (e-d i)=2^(d i)*(3^L*u)-b i at auxbook
  have suffix := Shadow17Suffix.full i (3^L*u) w y hi K hw he
  have mbook : orbit m (e+w)=y := by
    rw [show e+w=(e-d i)+(w+d i) by omega,orbit_add,auxbook,suffix]
  have nbook := Shadow17Books.main q i u hi hu
  rw [←nform] at nbook
  have N : orbit (27*root+20) (11*q+A i)=2^w*y := by
    rwa [show 27*root+37-17=27*root+20 by omega,yform,
      show c i+2^w*y-c i=2^w*y by omega] at nbook
  have nbook' : orbit (27*root+20) (11*q+A i+w)=y := by
    rw [orbit_add,N,Shadow17Suffix.evenPeel]
  exact Shadow17RegionalAdapter.paid root m _ _ hm bound (nbook'.trans mbook.symm) all

theorem freshUniform (t q i u w y : Nat) (hq : 80≤q) (hi : i<7) (hu : 18≤u) (hw : w0 i≤w)
    (nform : 27*Shadow17Freshness.a t+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*y) :
    LiveNow (Shadow17Freshness.a t) ∧ ¬CompressionDelta.Updated (Shadow17Freshness.a t) ∧
      ((∀ j,newRank j<newRank (Shadow17Freshness.a t)→Transfer j)→Transfer (Shadow17Freshness.a t)) := by
  obtain ⟨live,fresh⟩ := Shadow17Active.fresh t
  exact ⟨live,fresh,uniform _ q i u w y hq hi hu hw nform yform⟩
end Shadow17Uniform
