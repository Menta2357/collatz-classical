import ShadowOrientedPositiveAllTailsSharp
namespace ShadowOrientedSeed216
open ShadowOrientedPositiveAllTailsSharp ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

def walk (n : Nat) : Nat → Nat × Nat
  | 0 => (n,0)
  | k+1 => let p := walk n k
           (shortcut p.1,p.2+(if p.1%2=1 then 1 else 0))

theorem walk_correct (n k : Nat) : walk n k=(orbit n k,oddCount n k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [walk,ih,orbit,oddCount]

def clock (n : Nat) : Nat := if (walk n 215).1=1 then 215 else 216

def check (r : Nat) : Bool :=
  let kx := clock (X r)
  let ky := clock (Y r)
  let px := walk (X r) kx
  let py := walk (Y r) ky
  decide (px.1=1 ∧ py.1=1 ∧
    kx≤216 ∧ ky≤216 ∧
    3≤1+px.2+(216-kx)/2 ∧ 3≤3+py.2+(216-ky)/2 ∧
    136*3^(max (1+px.2+(216-kx)/2) (3+py.2+(216-ky)/2))≤9*2^216 ∧
    3≤1+px.2+(217-kx)/2 ∧ 3≤3+py.2+(217-ky)/2 ∧
    136*3^(max (1+px.2+(217-kx)/2) (3+py.2+(217-ky)/2))≤9*2^217)

theorem sound {r : Nat} (ok : check r=true) {h c : Nat} (hh : 216≤h)
    (hc : c%2=1) (rev : Bool) : ¬WMin (r+2^h*c) rev := by
  unfold check at ok
  simp only [decide_eq_true_eq,walk_correct,Prod.fst,Prod.snd] at ok
  rcases ok with ⟨px,py,hx,hy,e,f,p,e',f',p'⟩
  apply ShadowOrientedPositiveAllTailsSharp.uniform px py _ _ hh hc rev
  · exact ⟨hx,hy,e,f,p⟩
  · exact ⟨by omega,by omega,e',f',p'⟩

end ShadowOrientedSeed216
