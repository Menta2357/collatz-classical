import Rest28Variable
import OddK16

namespace Rest28Odd
open Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
open OddK16 (Derives stride bits)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Domain (w H l h : Nat) (ls : List Nat) (B s : Nat) : Prop :=
  m w=1+4^H*B ∧ 3^H*B=8*s-1 ∧ Derives l h ls s

def Guard (w : Nat) := ∃ H l h ls B s, Domain w H l h ls B s
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem residue {l h s : Nat} {ls : List Nat} (d : Derives l h ls s) : s%16=11 := by
  cases d with
  | base g => have := OddK16.shape g; omega
  | next e _ => have := VariableK16.shape e; omega

-- The old fixed-depth language embeds by repeating height one.
theorem embed {n s : Nat} (d : RecursiveK16.Derives n s) :
    VariableK16.Derives (List.replicate n 1) s := by
  induction d with
  | start w => exact VariableK16.Derives.base w
  | next k _ ih =>
    rw [List.replicate_succ]
    refine VariableK16.Derives.next ?_ ih
    refine ⟨by decide,237+324*k,by omega,?_,?_⟩
    all_goals simp only [Nat.pow_one]; omega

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

private theorem factor {B D : Nat} (hb : B%2=1) (hd : D%2=1)
    (h l : Nat) (eq : 4^h*B=4^l*D) : h=l ∧ B=D := by
  induction h generalizing l with
  | zero =>
    cases l with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq; exact ⟨rfl,eq⟩
    | succ l =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq
      omega
  | succ h ih =>
    cases l with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq
      omega
    | succ l =>
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 4 (4^l)] at eq
      obtain ⟨e,b⟩ := ih l (Nat.eq_of_mul_eq_mul_left (by decide : 0<4) eq)
      exact ⟨congrArg Nat.succ e,b⟩


theorem anchors {w H J B D s t : Nat}
    (e : m w=1+4^H*B) (c : 3^H*B=8*s-1) (hs : 0<s)
    (f : m w=1+4^J*D) (a' : 3^J*D=8*t-1) (ht : 0<t) :
    H=J ∧ B=D ∧ s=t := by
  obtain ⟨rfl,rfl⟩ := factor (oddPart c hs) (oddPart a' ht) H J
    (Nat.add_left_cancel (e.symm.trans f))
  exact ⟨rfl,rfl,by omega⟩

theorem unique {w H l h B s J j n D t : Nat} {ls js : List Nat}
    (g : Domain w H l h ls B s) (f : Domain w J j n js D t) :
    H=J ∧ l=j ∧ h=n ∧ ls=js ∧ B=D ∧ s=t := by
  obtain ⟨e,c,d⟩ := g
  obtain ⟨e',c',d'⟩ := f
  have := residue d
  have ht := residue d'
  obtain ⟨he,hb,st⟩ := anchors e c (by omega) e' c' (by omega)
  obtain ⟨hl,hh,hw⟩ := OddK16.uniqueWord d d' st
  exact ⟨he,hl,hh,hw,hb,st⟩

theorem crt (H l h : Nat) (n : List Nat) (hl : 1 ≤ l) (ok : ∀ l ∈ n, 1 ≤ l) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B s, Domain (w₀+4^H*8*stride l h n*u) H l h n B s := by
  obtain ⟨r,_,dr⟩ := OddK16.progression l h hl n ok
  have dr0 := dr 0
  rw [Nat.mul_zero,Nat.add_zero] at dr0
  have hr := residue dr0
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*H) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^H*b at E
  obtain ⟨v,k,K⟩ := solve (3^H*b) (3^H*D) (8*r-1) (3+bits l h n)
    (oddmul (odd3 H) (by decide +kernel))
  rw [Nat.pow_add] at K
  change 3^H*b+3^H*D*v=8*r-1+8*stride l h n*k at K
  refine ⟨x+4^H*v,?_⟩
  intro u
  let j := v+8*stride l h n*u
  let z := k+3^H*D*u
  refine ⟨b+D*j,r+stride l h n*z,?_,?_,dr z⟩
  · rw [show x+4^H*v+4^H*8*stride l h n*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,
            show 4^H*8*stride l h n*u=4^H*(8*stride l h n*u) by ac_rfl]]
    exact line E j
  · have ek : 3^H*(b+D*j)=8*r-1+8*stride l h n*z := by
      rw [Nat.mul_add,← Nat.mul_assoc (3^H) D j]
      exact line K u
    rw [ek,Nat.mul_assoc 8 (stride l h n)]
    omega


theorem veto {w : Nat} (g : Guard w) : ¬Rest28Shadow34.Guard w := by
  obtain ⟨H,l,h,ls,B,s,e,c,d⟩ := g
  have hr := residue d
  unfold Rest28Shadow34.Guard
  rw [e,K16Iff.expanded_iff H B (oddPart c (by omega))]
  exact K16Iff.noLift (by omega)

theorem excludesOld {w J D t : Nat} {js : List Nat} (g : Guard w)
    (e' : m w=1+4^J*D) (c' : 3^J*D=8*t-1)
    (old : VariableK16.Derives js t) : False := by
  obtain ⟨H,l,h,ls,B,s,e,c,d⟩ := g
  have hs := residue d
  have ht : 0<t := by
    cases old with
    | base => omega
    | next f _ => exact Nat.lt_trans (VariableK16.descent f).1 (VariableK16.descent f).2
  exact OddK16.separateWords d old (anchors e c (by omega) e' c' ht).2.2

theorem separateTriple {w : Nat} (g : Guard w) : ¬Rest28Triple.Guard w := by
  rintro ⟨J,D,e,c⟩
  exact excludesOld g e (t:=1243+2048*((3^J*D)/16384)) (by omega)
    (VariableK16.Derives.base _)

theorem separateRecursive {w : Nat} (g : Guard w) : ¬Rest28Recursive.Guard w := by
  rintro ⟨J,n,D,t,_,e,c,d⟩
  exact excludesOld g e c (embed d)

theorem separateVariable {w : Nat} (g : Guard w) : ¬Rest28Variable.Guard w := by
  rintro ⟨J,ls,D,t,_,e,c,d⟩
  exact excludesOld g e c d

theorem disjoint {i : Nat} (g : Extra i) :
    ¬Rest28Shadow34.Extra i ∧ ¬Rest28Triple.Extra i ∧
    ¬Rest28Recursive.Extra i ∧ ¬Rest28Variable.Extra i := by
  obtain ⟨w,h,rfl⟩ := g
  refine ⟨?_,?_,?_,?_⟩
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

theorem bridge {w : Nat} (g : Guard w) : Converges (m w) → Converges (3*m w-2) := by
  obtain ⟨H,l,h,ls,B,s,e,c,d⟩ := g
  have hr := residue d
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [show 1+3^H*B=2*(4*s) by omega]
  exact Rest28Recursive.evenEnd (by omega) (OddK16.sound d)

theorem transfer (w : Nat) (g : Guard w) (get : Rest28Triple.Get (a+ad*w)) :
    Transfer (a+ad*w) :=
  Rest28Triple.route w (bridge g) get

theorem allWords (H l h : Nat) (ls : List Nat) (hl : 1 ≤ l) (ok : ∀ j ∈ ls, 1 ≤ j) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*8*stride l h ls*u;
      (∃ B s, Domain w H l h ls B s) ∧
      (Rest28Triple.Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,p⟩ := crt H l h ls hl ok
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,s,d⟩ := p u
  exact ⟨⟨B,s,d⟩,transfer _ ⟨H,l,h,ls,B,s,d⟩⟩

end Rest28Odd
