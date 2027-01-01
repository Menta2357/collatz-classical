import ShadowOrientedNegativeCycleTailScoreV2
namespace ShadowOrientedNegativeSeed214
open ShadowOrientedNegativeCycleTailScoreV2 ShadowOrientedNegativePrefix ShadowOrientedPrice43NarrowDual
open ShadowOrientedNegativeSeed (walk walk_correct)
set_option maxHeartbeats 1500000

def badF : List Nat := [1,2,3]
def badR : List Nat := [1,2,3,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,21,23,25,28,30,31]
def Kf (r : Nat) : Nat := if r=1 then 81 else 108
def Kr (r : Nat) : Nat := if r=2732 then 9 else 12

def hit (n q k minQ : Nat) : Nat → Nat
  | 0 => k
  | f+1 => if (n=1 ∨ n=5 ∨ n=17) ∧ minQ≤q then k
           else hit (minusStep n) (q+(if n%2=1 then 1 else 0)) (k+1) minQ f

def kx (r : Nat) : Nat := hit (3*r-2) 0 0 2 208
def ky (r : Nat) : Nat := hit (27*r-20) 0 0 0 208

def check (r : Nat) : Bool :=
  let k := kx r
  let l := ky r
  let px := walk (3*r-2) k
  let py := walk (27*r-20) l
  let cost := 21*max (2^(214-k)*3^(1+px.2)) (2^(214-l)*3^(3+py.2))
  decide (0<r ∧ r≤8192 ∧ k+6≤214 ∧ l+6≤214 ∧
    (px.1=1 ∨ px.1=5 ∨ px.1=17) ∧ (py.1=1 ∨ py.1=5 ∨ py.1=17) ∧
    3≤1+px.2 ∧ (r∉badF → cost≤Kf r*(2^214-r)) ∧ (r∉badR → cost≤Kr r*(2^214-r)))

theorem sound {r : Nat} (ok : check r=true) {h c : Nat} (hh : 214≤h) (cp : 0<c)
    (rev : Bool) (eligible : if rev then r∉badR else r∉badF) :
    ¬WMin (2^h*c-r) rev := by
  unfold check at ok
  simp only [decide_eq_true_eq,walk_correct,Prod.fst,Prod.snd] at ok
  rcases ok with ⟨rp,rh,hx,hy,bx,byy,ex3,pf,pr⟩
  have B : r≤2^214 := by omega
  have R := negativeResidue rp rh (by omega : 13≤h) cp
  cases rev
  · have E : r∉badF := eligible
    have H := pf E
    apply uniform rp hx hy B rfl rfl bx byy ex3 H hh cp false
    by_cases D : r=1
    · simp [Kf,D]
      exact lowerForward _
    · have G : (2^h*c-r)%8192≠8191 := by omega
      simp only [Kf,if_neg D]
      exact lowerForwardFull G
  · have E : r∉badR := eligible
    have H := pr E
    apply uniform rp hx hy B rfl rfl bx byy ex3 H hh cp true
    by_cases D : r=2732
    · simp only [Kr,D,if_true]
      exact ShadowOrientedPositiveGeneralShiftV2.lower _ true
    · have G : (2^h*c-r)%8192≠5460 := by omega
      simp only [Kr,if_neg D]
      exact lowerReverseFull G

end ShadowOrientedNegativeSeed214
