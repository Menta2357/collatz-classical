import ShadowNeighborLaterBookV2
import ShadowNeighborLaterTableV2
import ShadowNeighborSource
namespace ShadowNeighborLaterPriceAll
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open Shadow17Books (A c)
open ShadowNeighborLaterTableV2 (row Supported)
open Shadow17Aux (E base)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem source (root q i w u r v h z e : Nat) (hq : 80≤q) (he : 2*e≤q+2) (hi : i<7) (hs : Supported i w r)
    (hu : 18≤u) (hv : 0<v) (hh : ShadowNeighborLaterTableV2.minH i≤h)
    (nform : 27*root+37=2^(11*q+A i)*u)
    (yform : 3^(7*q+i)*u=c i+2^w*ShadowLowRunBook.y r v)
    (endform : 3^(r+2)*v=1+2^h*z) :
    ∃ m f, 0<m ∧ 2^e*(m+5)≤27*root+37 ∧
      orbit (27*root+20) (11*q+A i+w+r+1+h)=z ∧
      orbit m (f+w+r+1+h)=z := by
  let R := row i w r
  have H := ShadowNeighborLaterTableV2.cover i w r hs
  change ShadowLowBridge.Valid R ∧ R.C+3^(r+2)*2^w=3^(r+2)*c i+2^(w+r+1) ∧
    R.W=w+r+1+ShadowNeighborLaterTableV2.minH i ∧ 4≤R.p ∧ R.p≤7 ∧ R.d≤2 ∧ (R.B=5∨R.B=7) ∧
    3*(i+r+2)+2*R.d+3≤3*R.p+2*A i at H
  obtain ⟨ok,ce,hW,hp,hp',hd,hb,margin⟩ := H
  let L := 7*q+i+r+2-R.p
  have HL : R.p+L=7*q+i+r+2 := by unfold L;omega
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
  have P : e+f≤11*q+A i := by omega
  have G := Nat.pow_le_pow_right (by decide : 0<2) P
  rw [Nat.pow_add] at G
  have H := Nat.mul_le_mul_right u G
  rw [Nat.mul_assoc,←M,←nform] at H
  have bound : 2^e*(m+5)≤27*root+37 := Nat.le_trans (Nat.mul_le_mul_left (2^e) (by omega)) H
  have eq := ShadowNeighborLaterBook.formula (7*q+i) u i w r v h z R.C hv ce yform endform
  have S : 3^R.p*(3^L*u)=R.C+2^(w+r+1+h)*z := by
    rw [←Nat.mul_assoc,←Nat.pow_add,HL]
    exact eq
  have auxbook := Shadow17Aux.aux L R.B R.d u hb hu
  change orbit m (f-R.d)=2^R.d*(3^L*u)-R.B at auxbook
  have suffix := ShadowLowBridge.full R ok (3^L*u) (w+r+1+h) z (by omega) S
  have mbook : orbit m (f+w+r+1+h)=z := by
    rw [show f+w+r+1+h=(f-R.d)+(w+r+1+h+R.d) by omega,orbit_add,auxbook,suffix]
  have nbook := Shadow17Books.main q i u hi hu
  rw [←nform] at nbook
  have N : orbit (27*root+20) (11*q+A i)=2^w*ShadowLowRunBook.y r v := by
    rwa [show 27*root+37-17=27*root+20 by omega,yform,
      show c i+2^w*ShadowLowRunBook.y r v-c i=2^w*ShadowLowRunBook.y r v by omega] at nbook
  have h2 : 2≤h := by
    unfold ShadowNeighborLaterTableV2.minH at hh
    split at hh <;> omega
  have H := ShadowNeighborLaterBookV2.terminal r v h z hv h2 endform
  have nbook0 : orbit (27*root+20) (11*q+A i+w)=ShadowLowRunBook.y r v := by
    rw [orbit_add,N,Shadow17Suffix.evenPeel]
  have nbook' : orbit (27*root+20) (11*q+A i+w+r+1+h)=z := by
    rw [show 11*q+A i+w+r+1+h=(11*q+A i+w)+(r+1+h) by omega,orbit_add,nbook0,H]
  exact ⟨m,f,hm,bound,nbook',mbook⟩

end ShadowNeighborLaterPriceAll
