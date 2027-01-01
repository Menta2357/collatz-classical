import Rest28Odd
import MixedWords
import Rest28OddShadow39

namespace Rest28Mixed
open Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
open MixedK16 (Move Base Derives OddEdge stride lengthBits)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Starts : List Move → Prop
  | .odd _ _ _ _ :: _ => True
  | _ => False

def Domain (w H : Nat) (b : Base) (xs : List Move) (B s : Nat) : Prop :=
  Starts xs ∧ m w=1+4^H*B ∧ 3^H*B=8*s-1 ∧ Derives b xs s

def Guard (w : Nat) := ∃ H b xs B s, Domain w H b xs B s
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem first {b : Base} {xs : List Move} {s : Nat} (p : Starts xs) (d : Derives b xs s) :
    ∃ l h t, OddEdge l h s t := by
  cases d with
  | stop => exact False.elim p
  | @next s t i ys e _ =>
    cases i with
    | even => exact False.elim p
    | odd l h _ _ => exact ⟨l,h,t,e⟩

theorem residue {b : Base} {xs : List Move} {s : Nat} (p : Starts xs) (d : Derives b xs s) :
    s%1024=987 := by
  obtain ⟨_,_,_,e⟩ := first p d
  exact MixedK16.shape e

theorem unique {w H J B D s t : Nat} {b c : Base} {xs ys : List Move}
    (g : Domain w H b xs B s) (f : Domain w J c ys D t) :
    H=J ∧ b=c ∧ xs=ys ∧ B=D ∧ s=t := by
  obtain ⟨p,e,x,d⟩ := g
  obtain ⟨p',e',x',d'⟩ := f
  have hs := residue p d
  have ht := residue p' d'
  obtain ⟨he,hb,st⟩ := Rest28Odd.anchors e x (by omega) e' x' (by omega)
  obtain ⟨bc,xy⟩ := MixedK16.uniqueWord d d' st
  exact ⟨he,bc,xy,hb,st⟩

private theorem oddmul {x y : Nat} (hx : x%2=1) (hy : y%2=1) : x*y%2=1 := by
  rw [Nat.mul_mod,hx,hy]
private theorem odd3 (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact oddmul ih (by decide)

-- Lift a linear congruence by one bit, preserving a nonnegative quotient.
private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩ := ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega,hv]
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]

private theorem line {A D r m x v : Nat} (e : A+D*x=r+m*v) (s : Nat) :
    A+D*(x+m*s)=r+m*(v+D*s) := by
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add m v, Nat.add_assoc]
  congr 1
  ac_rfl






private theorem oddPart {H B s : Nat} (c : 3^H*B=8*s-1) (hs : 0<s) : B%2=1 := by
  have hp : (3^H*B)%2=1 := by omega
  rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at hp
  exact hp


theorem crt (H : Nat) (base : Base) (xs : List Move) (p : Starts xs) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B s, Domain (w₀+4^H*8*stride base xs*u) H base xs B s := by
  obtain ⟨r,_,dr⟩ := MixedK16.progression base xs
  have dr0 := dr 0
  rw [Nat.mul_zero,Nat.add_zero] at dr0
  have hr := residue p dr0
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*H) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^H*b at E
  obtain ⟨v,k,K⟩ := solve (3^H*b) (3^H*D) (8*r-1) (3+lengthBits base xs)
    (oddmul (odd3 H) (by decide +kernel))
  rw [Nat.pow_add] at K
  change 3^H*b+3^H*D*v=8*r-1+8*stride base xs*k at K
  refine ⟨x+4^H*v,?_⟩
  intro u
  let j := v+8*stride base xs*u
  let z := k+3^H*D*u
  refine ⟨b+D*j,r+stride base xs*z,p,?_,?_,dr z⟩
  · rw [show x+4^H*v+4^H*8*stride base xs*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,
            show 4^H*8*stride base xs*u=4^H*(8*stride base xs*u) by ac_rfl]]
    exact line E j
  · have ek : 3^H*(b+D*j)=8*r-1+8*stride base xs*z := by
      rw [Nat.mul_add,← Nat.mul_assoc (3^H) D j]
      exact line K u
    rw [ek,Nat.mul_assoc 8 (stride base xs)]
    omega


theorem veto {w : Nat} (g : Guard w) : ¬Rest28Shadow34.Guard w := by
  obtain ⟨H,base,xs,B,s,p,e,c,d⟩ := g
  have hr := residue p d
  unfold Rest28Shadow34.Guard
  rw [e,K16Iff.expanded_iff H B (oddPart c (by omega))]
  exact K16Iff.noLift (by omega)

theorem excludesOld {w J D t : Nat} {js : List Nat} (g : Guard w)
    (e' : m w=1+4^J*D) (c' : 3^J*D=8*t-1)
    (old : VariableK16.Derives js t) : False := by
  obtain ⟨H,base,xs,B,s,p,e,c,d⟩ := g
  have hs := residue p d
  have ht : 0<t := by
    cases old with
    | base => omega
    | next f _ => exact Nat.lt_trans (VariableK16.descent f).1 (VariableK16.descent f).2
  have st := (Rest28Odd.anchors e c (by omega) e' c' ht).2.2
  subst t
  obtain ⟨_,_,_,g0⟩ := first p d
  cases old with
  | base => omega
  | next f _ => exact MixedK16.noEven g0 f


theorem separateTriple {w : Nat} (g : Guard w) : ¬Rest28Triple.Guard w := by
  rintro ⟨J,D,e,c⟩
  exact excludesOld g e (t:=1243+2048*((3^J*D)/16384)) (by omega)
    (VariableK16.Derives.base _)

theorem separateRecursive {w : Nat} (g : Guard w) : ¬Rest28Recursive.Guard w := by
  rintro ⟨J,n,D,t,_,e,c,d⟩
  exact excludesOld g e c (Rest28Odd.embed d)

theorem separateVariable {w : Nat} (g : Guard w) : ¬Rest28Variable.Guard w := by
  rintro ⟨J,ls,D,t,_,e,c,d⟩
  exact excludesOld g e c d


theorem separateOdd {w : Nat} (g : Guard w) : ¬Rest28Odd.Guard w := by
  obtain ⟨H,b,xs,B,s,p,e,c,d⟩ := g
  rintro ⟨J,l,h,ls,D,t,e',c',old⟩
  have hs := residue p d
  have ht := Rest28Odd.residue old
  have st := (Rest28Odd.anchors e c (by omega) e' c' (by omega)).2.2
  subst t
  obtain ⟨_,_,_,g0⟩ := first p d
  cases old with
  | base f => exact MixedK16.noTerminal g0 f
  | next f _ => exact MixedK16.noEven g0 f

theorem disjoint {i : Nat} (g : Extra i) :
    ¬Rest28Shadow34.Extra i ∧ ¬Rest28Triple.Extra i ∧
    ¬Rest28Recursive.Extra i ∧ ¬Rest28Variable.Extra i ∧ ¬Rest28Odd.Extra i := by
  obtain ⟨w,h,rfl⟩ := g
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact veto h (eq.symm ▸ hv)
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact separateTriple h (eq.symm ▸ hv)
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact separateRecursive h (eq.symm ▸ hv)
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact separateVariable h (eq.symm ▸ hv)
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact separateOdd h (eq.symm ▸ hv)

theorem fresh (w : Nat) : LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) := by
  rw [show a+ad*w=JointGate92V7Last22Guard.edge22 (28+32*(28955518313+34359738368*w)) by
    unfold a ad JointGate92V7Last22Guard.edge22
    omega]
  exact Rest28OddShadow39.freshOfOdd _ (by omega)

theorem bridge {w : Nat} (g : Guard w) : Converges (m w) → Converges (3*m w-2) := by
  obtain ⟨H,b,xs,B,s,p,e,c,d⟩ := g
  have hr := residue p d
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [show 1+3^H*B=2*(4*s) by omega]
  exact Rest28Recursive.evenEnd (by omega) (MixedK16.sound d)

theorem transfer (w : Nat) (g : Guard w) (get : Rest28Triple.Get (a+ad*w)) :
    Transfer (a+ad*w) :=
  Rest28Triple.route w (bridge g) get


theorem allWords (H l h : Nat) (hl : 1 ≤ l) (lim : 2*h ≤ l) (b : Base) (xs : List Move) :
    ∃ w₀ : Nat, ∀ u : Nat, let ys := Move.odd l h hl lim :: xs;
      let w := w₀+4^H*8*stride b ys*u;
      (∃ B s, Domain w H b ys B s) ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
      (Rest28Triple.Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,p⟩ := crt H b (Move.odd l h hl lim :: xs) (by exact True.intro)
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,s,d⟩ := p u
  let w := w₀+4^H*8*stride b (Move.odd l h hl lim :: xs)*u
  exact ⟨⟨B,s,d⟩,(fresh w).1,(fresh w).2,transfer w ⟨H,b,_,B,s,d⟩⟩

end Rest28Mixed
