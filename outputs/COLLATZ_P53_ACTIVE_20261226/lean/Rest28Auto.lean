import QCylinder
import Rest28Merge
namespace Rest28Auto
open Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
open MixedK16 (Move)
open QAutomaton (Tracks initial run hit)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

-- bs is the tail after the initial odd bit.
def Accepted (bs : List Bool) (s : Nat) : Prop :=
  0<s ∧ s%2=1 ∧ s%256≠219 ∧ s%256≠147 ∧ 8≤(true::bs).length ∧
  Tracks initial s (27*s-1) (true::bs) ∧ run initial (true::bs)=hit

def Domain (w H : Nat) (bs : List Bool) (B s : Nat) : Prop :=
  m w=1+4^H*B ∧ 3^H*B=8*s-1 ∧ Accepted bs s

def Guard (w : Nat) := ∃ H bs B s, Domain w H bs B s
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem progression {bs : List Bool} (g : ∃ s, Accepted bs s) :
    ∃ r : Nat, 0<r ∧ ∀ z, Accepted bs (r+2^(true::bs).length*z) := by
  obtain ⟨s,hp,_,a1,a2,len,tr,ok⟩ := g
  obtain ⟨r,hr,_,ho,p⟩ := QAutomaton.oddCylinder bs
  obtain ⟨k,ek⟩ := (p s hp).mp tr
  have div (u : Nat) : ∃ j, 2^(true::bs).length*u=256*j := by
    obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le len
    refine ⟨2^n*u,?_⟩
    rw [en,Nat.pow_add,Nat.mul_assoc]
  refine ⟨r,hr,?_⟩
  intro z
  obtain ⟨_,hk⟩ := div k
  obtain ⟨_,hz⟩ := div z
  exact ⟨by omega,by omega,by omega,by omega,len,(p _ (by omega)).mpr ⟨z,rfl⟩,ok⟩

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

theorem crt (H : Nat) {xs : List Bool} (g : ∃ s, Accepted xs s) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B s, Domain (w₀+4^H*8*2^(true::xs).length*u) H xs B s := by
  obtain ⟨r,hr,dr⟩ := progression g
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*H) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^H*b at E
  obtain ⟨v,k,K⟩ := solve (3^H*b) (3^H*D) (8*r-1) (3+(true::xs).length)
    (oddmul (odd3 H) (by decide +kernel))
  rw [Nat.pow_add] at K
  change 3^H*b+3^H*D*v=8*r-1+8*2^(true::xs).length*k at K
  refine ⟨x+4^H*v,?_⟩
  intro u
  let j := v+8*2^(true::xs).length*u
  let z := k+3^H*D*u
  refine ⟨b+D*j,r+2^(true::xs).length*z,?_,?_,dr z⟩
  · rw [show x+4^H*v+4^H*8*2^(true::xs).length*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,
            show 4^H*8*2^(true::xs).length*u=4^H*(8*2^(true::xs).length*u) by ac_rfl]]
    exact line E j
  · have ek : 3^H*(b+D*j)=8*r-1+8*2^(true::xs).length*z := by
      rw [Nat.mul_add,← Nat.mul_assoc (3^H) D j]
      exact line K u
    rw [ek,Nat.mul_assoc 8 (2^(true::xs).length)]
    omega

theorem veto {w : Nat} (g : Guard w) : ¬Rest28Shadow34.Guard w := by
  obtain ⟨H,xs,B,s,e,c,d⟩ := g
  have hr := d.1
  unfold Rest28Shadow34.Guard
  rw [e,K16Iff.expanded_iff H B (oddPart c (by omega))]
  exact K16Iff.noLift (by omega)

theorem root {b : MergeK16.Base} {ys : List Move} {t : Nat}
    (d : MergeK16.Derives b ys t) : t%256=219 ∨ t%256=147 := by
  cases d with
  | stop h =>
    cases b with
    | prior c => exact Or.inl (MergeK16.priorResidue h)
    | merge => obtain ⟨u,rfl⟩ := h; omega
  | @next s t i xs e _ =>
    cases i with
    | even => have := VariableK16.shape e; omega
    | odd => have := MixedK16.shape e; omega

theorem excludesMerge {w J D t : Nat} {b : MergeK16.Base} {ys : List Move} (g : Guard w)
    (e' : m w=1+4^J*D) (c' : 3^J*D=8*t-1)
    (old : MergeK16.Derives b ys t) : False := by
  obtain ⟨H,xs,B,s,e,c,hp,_,a1,a2,_⟩ := g
  have := root old
  have st := (Rest28Odd.anchors e c hp e' c' (by omega)).2.2
  omega

theorem separateMerge {w : Nat} (g : Guard w) : ¬Rest28Merge.Guard w := by
  rintro ⟨J,ys,D,t,e,c,d⟩
  exact excludesMerge g e c d

theorem excludesMixed {w J D t : Nat} {b : MixedK16.Base} {ys : List Move} (g : Guard w)
    (e' : m w=1+4^J*D) (c' : 3^J*D=8*t-1)
    (old : MixedK16.Derives b ys t) : False := by
  exact excludesMerge g e' c' (MergeK16.embed old)

theorem excludesOld {w J D t : Nat} {js : List Nat} (g : Guard w)
    (e : m w=1+4^J*D) (c : 3^J*D=8*t-1)
    (old : VariableK16.Derives js t) : False := by
  obtain ⟨_,d⟩ := Rest28Merge.embedVariable old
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
  obtain ⟨_,_,p⟩ := Rest28Merge.embedOdd d
  exact excludesMixed g e c p

theorem separateMixed {w : Nat} (g : Guard w) : ¬Rest28Mixed.Guard w := by
  rintro ⟨J,b,ys,D,t,_,e,c,d⟩
  exact excludesMixed g e c d

theorem disjoint {i : Nat} (g : Extra i) :
    ¬Rest28Shadow34.Extra i ∧ ¬Rest28Triple.Extra i ∧
    ¬Rest28Recursive.Extra i ∧ ¬Rest28Variable.Extra i ∧ ¬Rest28Odd.Extra i ∧ ¬Rest28Mixed.Extra i ∧ ¬Rest28Merge.Extra i := by
  obtain ⟨w,h,rfl⟩ := g
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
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

  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact separateMerge h (eq.symm ▸ hv)

theorem fresh (w : Nat) : LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) :=
  Rest28Mixed.fresh w

theorem bridge {w : Nat} (g : Guard w) : Converges (m w) → Converges (3*m w-2) := by
  obtain ⟨H,xs,B,s,e,c,d⟩ := g
  have hr := d.1
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [show 1+3^H*B=2*(4*s) by omega]
  exact Rest28Recursive.evenEnd (by omega) (QAutomaton.sound hr d.2.2.2.2.2.1 d.2.2.2.2.2.2)

theorem transfer (w : Nat) (g : Guard w) (get : Rest28Triple.Get (a+ad*w)) :
    Transfer (a+ad*w) :=
  Rest28Triple.route w (bridge g) get

theorem allWords (H : Nat) {xs : List Bool} (g : ∃ s, Accepted xs s) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*8*2^(true::xs).length*u;
      (∃ B s, Domain w H xs B s) ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
      (Rest28Triple.Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,p⟩ := crt H g
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,s,d⟩ := p u
  let w := w₀+4^H*8*2^(true::xs).length*u
  exact ⟨⟨B,s,d⟩,(fresh w).1,(fresh w).2,transfer w ⟨H,xs,B,s,d⟩⟩

end Rest28Auto
