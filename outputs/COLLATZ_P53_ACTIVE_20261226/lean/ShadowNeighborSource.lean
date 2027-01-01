import ShadowNeighborTable
import ShadowLowRunBook
import Shadow17Uniform
namespace ShadowNeighborSource
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open Shadow17Books (A c)
open ShadowNeighborTable (row Supported)
open Shadow17Aux (E base)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem source (root q i w u r v : Nat) (hq : 100≤q) (hi : i<7) (hs : Supported i w)
    (hu : 18≤u) (hv : 0<v)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v) :
    ∃ m f, 0<m ∧ 2^41*(m+5)≤27*root+37 ∧
      orbit (27*root+20) (11*q+A i+w)=ShadowLowRunBook.y r v ∧
      orbit m (f+w+1)=2^r*v-1 := by
  let R := row i w
  have H := ShadowNeighborTable.cover i w hs
  change ShadowLowBridge.Valid R ∧ R.C=c i+2^w ∧ 2≤R.p ∧ R.p≤7 ∧
    1≤R.d ∧ R.d≤2 ∧ (R.B=5∨R.B=7) ∧ R.W=w+1 at H
  obtain ⟨ok,ce,hp,hp',hd,hd',hb,hW⟩ := H
  let L := 7*q+i-R.p
  have HL : R.p+L=7*q+i := by unfold L;omega
  let f := E L R.B R.d
  let B := base L R.B
  let m := 2^f*u-B
  have hB : 5≤B ∧ B≤7 := by
    unfold B base
    split
    · rcases hb with h|h <;> omega
    · split <;> decide
  have U : 18≤2^f*u := by
    have H := Nat.mul_le_mul_right u (show 1≤(2:Nat)^f by exact Nat.pow_pos (by decide))
    simp only [Nat.one_mul] at H
    exact Nat.le_trans hu H
  have hm : 0<m := by unfold m;omega
  have M : m+B=2^f*u := by unfold m;omega
  have de : R.d≤f := by unfold f E;omega
  have F := ShadowLowStep.auxBound L R.B R.d hb
  change 2*f≤3*L+2*R.d+1 at F
  have Lb : L≤7*q+4 := by unfold L;omega
  have P : 41+f≤11*q+A i := by omega
  have bound := Shadow17RegionalAdapter.powers root m (11*q+A i) f u B hB.1 P nform M
  let z := 2^r*v-1
  have Z : 0<2^r*v := Nat.mul_pos (Nat.pow_pos (by decide)) hv
  have yz : ShadowLowRunBook.y r v=2*z+1 := by
    unfold ShadowLowRunBook.y z
    rw [Nat.pow_succ,show 2^r*2*v=2*(2^r*v) by ac_rfl]
    omega
  have eq : 3^R.p*(3^L*u)=R.C+2^(w+1)*z := by
    rw [←Nat.mul_assoc,←Nat.pow_add,HL,yform,yz,ce,Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    rw [show 2^w*(2*z)=2^w*2*z by ac_rfl]
    omega
  have auxbook := Shadow17Aux.aux L R.B R.d u hb hu
  change orbit m (f-R.d)=2^R.d*(3^L*u)-R.B at auxbook
  have suffix := ShadowLowBridge.full R ok (3^L*u) (w+1) z (by omega) eq
  have mbook : orbit m (f+w+1)=z := by
    rw [show f+w+1=(f-R.d)+(w+1+R.d) by omega,orbit_add,auxbook,suffix]
  have nbook := Shadow17Books.main q i u hi hu
  rw [←nform] at nbook
  have N : orbit (27*root+20) (11*q+A i)=2^w*ShadowLowRunBook.y r v := by
    rwa [show 27*root+37-17=27*root+20 by omega,yform,
      show c i+2^w*ShadowLowRunBook.y r v-c i=2^w*ShadowLowRunBook.y r v by omega] at nbook
  have nbook' : orbit (27*root+20) (11*q+A i+w)=ShadowLowRunBook.y r v := by
    rw [orbit_add,N,Shadow17Suffix.evenPeel]
  exact ⟨m,f,hm,bound,nbook',mbook⟩
end ShadowNeighborSource
