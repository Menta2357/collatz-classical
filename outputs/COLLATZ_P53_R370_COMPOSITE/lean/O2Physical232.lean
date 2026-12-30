import R370O2Bridge127
import Selector370Data

/-! The two physical joins and the price are valid before the final
binary restriction. No historical induction premise is needed here. -/
namespace R370O2Row232
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open Phase85Unweighted (Prog meet_sound)
open P53Balance (NewDown newRank weights522)
open R370O2Bridge127 (a w d)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def n (t : Nat) := 126567 + 177147*t
def v (t : Nat) := 785575889959 + 1099511627776*t
def row (t : Nat) := 232 + 243*v t
def i (t : Nat) := 27*row t
def leaf (t : Nat) := d (n t)
def center (t : Nat) := 147104500984022 + 205891132094649*t
def seed : Nat := 17639019667528145035452539947865684268071409
def param (r : Nat) := seed + 2^146*r
def origin (r : Nat) := i (param r)
def source (r : Nat) := leaf (param r)

theorem row_mem (t : Nat) : Pruned370.Rem Selector370Data.root (row t) :=
  ⟨⟨232,243⟩,v t,by rfl,rfl⟩

theorem forms (t : Nat) :
    i t = 5154163414027263 + 7213895789838336*t ∧
    leaf t = 206632385470009 + 289207845356544*t ∧
    27*i t+23 = 4*a (n t) := by
  rw [(R370O2Bridge127.forms (n t)).1]
  simp only [i,row,v,leaf,d,w,n,Nat.reducePow]
  omega

theorem enter (t : Nat) :
    orbit (X (i t)) 2 = a (n t) ∧ orbit (Y (i t)) 2 = 3*a (n t)-2 := by
  have E := forms t
  obtain ⟨u,eu⟩ : ∃ u, i t = 3+4*u := ⟨i t/4,by omega⟩
  have hx := meet_sound ⟨11,12⟩ 2 ⟨26,27⟩ 0 (by decide +kernel) u
  have hy := meet_sound ⟨101,108⟩ 2 ⟨76,81⟩ 0 (by decide +kernel) u
  change orbit (11+12*u) 2=26+27*u at hx
  change orbit (101+108*u) 2=76+81*u at hy
  rw [show X (i t)=11+12*u by unfold X; omega,
      show Y (i t)=101+108*u by unfold Y; omega,hx,hy]
  omega

theorem joins (t : Nat) :
    orbit (X (i t)) 31 = orbit (X (leaf t)) 1 ∧
    orbit (Y (i t)) 40 = orbit (Y (leaf t)) 10 := by
  have H := R370O2Bridge127.meets (n t)
  obtain ⟨hx,hy⟩ := enter t
  rw [show 31=2+29 by rfl,show 40=2+38 by rfl,orbit_add,orbit_add (Y (i t)),hx,hy]
  exact ⟨H.1,H.2.1⟩

theorem fromLeaf (t : Nat) (pay : Transfer (leaf t)) : Transfer (i t) := by
  intro hx
  have Xd := (converges_shift (X (i t)) 31).mpr hx
  rw [(joins t).1] at Xd
  have Yd := pay ((converges_shift _ 1).mp Xd)
  apply (converges_shift _ 40).mp
  rw [(joins t).2]
  exact (converges_shift _ 10).mpr Yd

theorem leafCuts (t : Nat) :
    orbit (X (leaf t)) 10=center t ∧ orbit (Y (leaf t)) 10=3*center t-4 := by
  have hx := meet_sound ⟨2334088877,4897760256⟩ 10 ⟨553890233,1162261467⟩ 0
    (by decide +kernel) (n t)
  change orbit (2334088877+4897760256*n t) 10=553890233+1162261467*n t at hx
  have hy := (R370O2Bridge127.leafY (n t)).1
  have ed : X (leaf t) = 2334088877+4897760256*n t := by
    simp only [X,leaf,d,w,Nat.reducePow]
    omega
  rw [ed,hx,show leaf t=d (n t) by rfl,hy]
  simp only [center,n,R370O2Bridge127.terminal,Nat.reducePow]
  omega

theorem originCuts (t : Nat) :
    orbit (X (i t)) 40=center t ∧ orbit (Y (i t)) 40=3*center t-4 := by
  refine ⟨?_,(joins t).2.trans (leafCuts t).2⟩
  rw [show 40=31+9 by rfl,orbit_add,(joins t).1,←orbit_add]
  exact (leafCuts t).1

theorem margin (t : Nat) :
    4096*newRank (leaf t) + 5822037755881432359 + 8148669392423485440*t ≤
    729*newRank (i t) := by
  have ed : AutoRank.wt weights522 (leaf t) = 1 := by
    have H := AutoRank.upper weights522 778029625 1632586752 (n t)
    rw [show AutoRank.high weights522 778029625 1632586752=1 by decide +kernel] at H
    have hf : leaf t=778029625+1632586752*n t := (R370O2Bridge127.forms (n t)).2.2.1
    rw [hf]
    exact Nat.le_antisymm H (AutoRank.baseBound _ _)
  have lo : 2*i t+1 ≤ newRank (i t) :=
    Nat.le_mul_of_pos_left _ (AutoRank.baseBound _ _)
  have hi : newRank (leaf t)=2*leaf t+1 := by
    unfold newRank AutoRank.rank
    rw [ed,Nat.one_mul]
  have E := forms t
  omega

theorem price (t : Nat) : NewDown (i t) (leaf t) := by
  have := margin t
  unfold NewDown
  omega

theorem center_mod (r : Nat) : (center (param r)+1)%2^146=0 := by
  have E : center (param r)+1 = 2^146*(40712963805201+205891132094649*r) := by
    simp only [center,param,seed,Nat.reducePow]
    omega
  rw [E,Nat.mul_mod_right]

theorem residues (r : Nat) :
    origin r%2048=1023 ∧ source r%2048=569 ∧
    origin r%54=27 ∧ source r%54=1 ∧
    origin r%3888=1647 ∧ source r%3888=1945 := by
  unfold origin source
  rw [(forms (param r)).1,(forms (param r)).2.1]
  simp only [param,seed,Nat.reducePow]
  omega

theorem progression (r : Nat) :
    v (param r)=v seed+2^186*r ∧
    origin r=127246049716456890702229208635703679808777815977118027762687+3^8*2^186*r ∧
    source r=5101342872247517930889832621619037299791157241311242920505+289207845356544*2^146*r := by
  unfold origin source
  rw [(forms (param r)).1,(forms (param r)).2.1]
  simp only [v,param,seed,Nat.reducePow]
  omega

end R370O2Row232
