import MergeK16
import Rest28Mixed

namespace Rest28Merge
open Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
open MixedK16 (Move)
open MergeK16 (Derives stride lengthBits)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Domain (w H : Nat) (xs : List Move) (B s : Nat) : Prop :=
  m w=1+4^H*B ∧ 3^H*B=8*s-1 ∧ Derives .merge xs s

def Guard (w : Nat) := ∃ H xs B s, Domain w H xs B s
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem positive {xs : List Move} {s : Nat} (d : Derives .merge xs s) : 0<s := by
  cases d with
  | stop g => obtain ⟨u,rfl⟩ := g; omega
  | next e _ => exact Nat.lt_trans (MixedK16.decreases e).1 (MixedK16.decreases e).2

theorem unique {w H J B D s t : Nat} {xs ys : List Move}
    (g : Domain w H xs B s) (f : Domain w J ys D t) :
    H=J ∧ xs=ys ∧ B=D ∧ s=t := by
  obtain ⟨e,x,d⟩ := g
  obtain ⟨e',x',d'⟩ := f
  obtain ⟨he,hb,st⟩ := Rest28Odd.anchors e x (positive d) e' x' (positive d')
  exact ⟨he,(MergeK16.uniqueWord d d' st).2,hb,st⟩

theorem emptyZero (u : Nat) : ∃ B s, Domain (1133+2048*u) 0 [] B s := by
  let k := 10731226524583810854446576+19383245667680019896796723*u
  refine ⟨8*(147+256*k)-1,147+256*k,?_,?_,MergeK16.Derives.stop ⟨k,rfl⟩⟩
  · simp only [m,Nat.pow_zero,Nat.one_mul]
    unfold k
    omega
  · simp only [Nat.pow_zero,Nat.one_mul]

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


theorem crt (H : Nat) (xs : List Move) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B s, Domain (w₀+4^H*8*stride .merge xs*u) H xs B s := by
  obtain ⟨r,_,dr⟩ := MergeK16.progression .merge xs
  have dr0 := dr 0
  rw [Nat.mul_zero,Nat.add_zero] at dr0
  have hr := positive dr0
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*H) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^H*b at E
  obtain ⟨v,k,K⟩ := solve (3^H*b) (3^H*D) (8*r-1) (3+lengthBits .merge xs)
    (oddmul (odd3 H) (by decide +kernel))
  rw [Nat.pow_add] at K
  change 3^H*b+3^H*D*v=8*r-1+8*stride .merge xs*k at K
  refine ⟨x+4^H*v,?_⟩
  intro u
  let j := v+8*stride .merge xs*u
  let z := k+3^H*D*u
  refine ⟨b+D*j,r+stride .merge xs*z,?_,?_,dr z⟩
  · rw [show x+4^H*v+4^H*8*stride .merge xs*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,
            show 4^H*8*stride .merge xs*u=4^H*(8*stride .merge xs*u) by ac_rfl]]
    exact line E j
  · have ek : 3^H*(b+D*j)=8*r-1+8*stride .merge xs*z := by
      rw [Nat.mul_add,← Nat.mul_assoc (3^H) D j]
      exact line K u
    rw [ek,Nat.mul_assoc 8 (stride .merge xs)]
    omega


theorem veto {w : Nat} (g : Guard w) : ¬Rest28Shadow34.Guard w := by
  obtain ⟨H,xs,B,s,e,c,d⟩ := g
  have hr := positive d
  unfold Rest28Shadow34.Guard
  rw [e,K16Iff.expanded_iff H B (oddPart c (by omega))]
  exact K16Iff.noLift (by omega)



theorem embedVariable {ls : List Nat} {s : Nat} (d : VariableK16.Derives ls s) :
    ∃ ys, MixedK16.Derives .old ys s := by
  induction d with
  | base w => exact ⟨[],MixedK16.Derives.stop ⟨w,rfl⟩⟩
  | @next js l s t e _ ih =>
    obtain ⟨ys,p⟩ := ih
    exact ⟨Move.even l e.pos :: ys,MixedK16.Derives.next e p⟩

theorem embedOdd {l h s : Nat} {ls : List Nat} (d : OddK16.Derives l h ls s) :
    ∃ (hl : 1 ≤ l), ∃ ys, MixedK16.Derives (.direct l h hl) ys s := by
  induction d with
  | base g => exact ⟨g.1,[],MixedK16.Derives.stop g⟩
  | @next js j s t e _ ih =>
    obtain ⟨hl,ys,p⟩ := ih
    exact ⟨hl,Move.even j e.pos :: ys,MixedK16.Derives.next e p⟩

theorem excludesMixed {w J D t : Nat} {b : MixedK16.Base} {ys : List Move} (g : Guard w)
    (e' : m w=1+4^J*D) (c' : 3^J*D=8*t-1)
    (old : MixedK16.Derives b ys t) : False := by
  obtain ⟨H,xs,B,s,e,c,d⟩ := g
  have ht : 0<t := by
    cases old with
    | stop f => have := MergeK16.priorResidue f; omega
    | next f _ => exact Nat.lt_trans (MixedK16.decreases f).1 (MixedK16.decreases f).2
  have st := (Rest28Odd.anchors e c (positive d) e' c' ht).2.2
  subst t
  exact MergeK16.disjoint d old

theorem excludesOld {w J D t : Nat} {js : List Nat} (g : Guard w)
    (e : m w=1+4^J*D) (c : 3^J*D=8*t-1)
    (old : VariableK16.Derives js t) : False := by
  obtain ⟨_,d⟩ := embedVariable old
  exact excludesMixed g e c d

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
  rintro ⟨J,l,h,ls,D,t,e,c,d⟩
  obtain ⟨_,_,p⟩ := embedOdd d
  exact excludesMixed g e c p

theorem separateMixed {w : Nat} (g : Guard w) : ¬Rest28Mixed.Guard w := by
  rintro ⟨J,b,ys,D,t,_,e,c,d⟩
  exact excludesMixed g e c d

theorem disjoint {i : Nat} (g : Extra i) :
    ¬Rest28Shadow34.Extra i ∧ ¬Rest28Triple.Extra i ∧
    ¬Rest28Recursive.Extra i ∧ ¬Rest28Variable.Extra i ∧ ¬Rest28Odd.Extra i ∧ ¬Rest28Mixed.Extra i := by
  obtain ⟨w,h,rfl⟩ := g
  refine ⟨?_,?_,?_,?_,?_,?_⟩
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
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact separateMixed h (eq.symm ▸ hv)

theorem fresh (w : Nat) : LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) :=
  Rest28Mixed.fresh w

theorem bridge {w : Nat} (g : Guard w) : Converges (m w) → Converges (3*m w-2) := by
  obtain ⟨H,xs,B,s,e,c,d⟩ := g
  have hr := positive d
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [show 1+3^H*B=2*(4*s) by omega]
  exact Rest28Recursive.evenEnd (by omega) (MergeK16.sound d)

theorem transfer (w : Nat) (g : Guard w) (get : Rest28Triple.Get (a+ad*w)) :
    Transfer (a+ad*w) :=
  Rest28Triple.route w (bridge g) get



theorem allWords (H : Nat) (xs : List Move) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*8*stride .merge xs*u;
      (∃ B s, Domain w H xs B s) ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
      (Rest28Triple.Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,p⟩ := crt H xs
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,s,d⟩ := p u
  let w := w₀+4^H*8*stride .merge xs*u
  exact ⟨⟨B,s,d⟩,(fresh w).1,(fresh w).2,transfer w ⟨H,xs,B,s,d⟩⟩

end Rest28Merge
