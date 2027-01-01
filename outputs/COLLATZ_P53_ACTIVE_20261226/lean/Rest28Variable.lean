import Rest28Recursive
import VariableK16

namespace Rest28Variable
open Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
open VariableK16 (Derives stride bits)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192


def Eligible : List Nat → Prop
  | [] => False
  | l::_ => 2 ≤ l

def Domain (w h : Nat) (ls : List Nat) (B s : Nat) : Prop :=
  Eligible ls ∧ m w = 1+4^h*B ∧ 3^h*B = 8*s-1 ∧ Derives ls s

def Guard (w : Nat) := ∃ h ls B s, Domain w h ls B s
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem residue {ls : List Nat} {s : Nat} (hn : Eligible ls) (d : Derives ls s) :
    s%2048=987 := by
  cases d with
  | base => exact False.elim hn
  | @next js l s t e _ =>
    change 2 ≤ l at hn
    obtain ⟨b,_,h,_⟩ := e.data
    obtain ⟨j,hj⟩ : ∃ j, l=2+j := ⟨l-2,by omega⟩
    rw [hj,Nat.pow_add,Nat.mul_assoc (4^2)] at h
    change 81*s=75+128*(16*(4^j*b)) at h
    omega

theorem seed {w h B s : Nat} {n : List Nat} (g : Domain w h n B s) :
    (3^h*B)%16384=7895 := by
  obtain ⟨hn,_,c,d⟩ := g
  have := residue hn d
  omega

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





private theorem oddOfSeed {h B r : Nat} (e : (3^h*B)%16384=r) (hr : r%2=1) :
    B%2=1 := by
  have hp : (3^h*B)%2=1 := by omega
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

theorem unique {w h B s l D t : Nat} {n j : List Nat}
    (g : Domain w h n B s) (f : Domain w l j D t) :
    h=l ∧ n=j ∧ B=D ∧ s=t := by
  have hb := oddOfSeed (seed g) (by decide)
  have hd := oddOfSeed (seed f) (by decide)
  obtain ⟨hn,e,c,d⟩ := g
  obtain ⟨hj,e',c',d'⟩ := f
  obtain ⟨rfl,rfl⟩ := factor hb hd h l (Nat.add_left_cancel (e.symm.trans e'))
  have := residue hn d
  have st : s=t := by omega
  exact ⟨rfl,VariableK16.uniqueWord d d' st,rfl,st⟩


theorem crt (h : Nat) (n : List Nat) (hn : Eligible n) (ok : ∀ l ∈ n, 1 ≤ l) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B s, Domain (w₀+4^h*8*stride n*u) h n B s := by
  obtain ⟨r,_,dr⟩ := VariableK16.progression n ok
  have dr0 := dr 0
  rw [Nat.mul_zero,Nat.add_zero] at dr0
  have hr := residue hn dr0
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*h) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^h*b at E
  obtain ⟨v,k,K⟩ := solve (3^h*b) (3^h*D) (8*r-1) (3+bits n)
    (oddmul (odd3 h) (by decide +kernel))
  rw [Nat.pow_add] at K
  change 3^h*b+3^h*D*v=8*r-1+8*stride n*k at K
  refine ⟨x+4^h*v,?_⟩
  intro u
  let j := v+8*stride n*u
  let z := k+3^h*D*u
  refine ⟨b+D*j,r+stride n*z,hn,?_,?_,dr z⟩
  · rw [show x+4^h*v+4^h*8*stride n*u=x+4^h*j by
          unfold j
          rw [Nat.mul_add (4^h) v,Nat.add_assoc,
            show 4^h*8*stride n*u=4^h*(8*stride n*u) by ac_rfl]]
    exact line E j
  · have ek : 3^h*(b+D*j)=8*r-1+8*stride n*z := by
      rw [Nat.mul_add,← Nat.mul_assoc (3^h) D j]
      exact line K u
    rw [ek,Nat.mul_assoc 8 (stride n)]
    omega

theorem veto {w : Nat} (g : Guard w) : ¬Rest28Shadow34.Guard w := by
  obtain ⟨h,n,B,s,f⟩ := g
  have hp := oddOfSeed (seed f) (by decide)
  have hc := seed f
  unfold Rest28Shadow34.Guard
  rw [f.2.1,K16Iff.expanded_iff h B hp]
  exact K16Iff.noLift (by omega)

theorem separate {w : Nat} (g : Guard w) : ¬Rest28Triple.Guard w := by
  obtain ⟨h,n,B,s,f⟩ := g
  rintro ⟨l,D,e,c⟩
  have hc := seed f
  obtain ⟨rfl,rfl⟩ := factor (oddOfSeed hc (by decide)) (oddOfSeed c (by decide))
    h l (Nat.add_left_cancel (f.2.1.symm.trans e))
  omega


theorem separateRecursive {w : Nat} (g : Guard w) : ¬Rest28Recursive.Guard w := by
  obtain ⟨h,n,B,s,f⟩ := g
  rintro ⟨l,j,D,t,p⟩
  have hc := seed f
  have hd := Rest28Recursive.seed p
  obtain ⟨rfl,rfl⟩ := factor (oddOfSeed hc (by decide)) (oddOfSeed hd (by decide))
    h l (Nat.add_left_cancel (f.2.1.symm.trans p.2.1))
  omega

theorem disjoint {i : Nat} (g : Extra i) :
    ¬Rest28Shadow34.Extra i ∧ ¬Rest28Triple.Extra i ∧ ¬Rest28Recursive.Extra i := by
  obtain ⟨w,h,rfl⟩ := g
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact veto h (eq.symm ▸ hv)
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact separate h (eq.symm ▸ hv)
  · rintro ⟨v,hv,e⟩
    have eq : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel e)
    exact separateRecursive h (eq.symm ▸ hv)

theorem bridge {w : Nat} (g : Guard w) : Converges (m w) → Converges (3*m w-2) := by
  obtain ⟨h,n,B,s,hn,e,c,d⟩ := g
  have hr := residue hn d
  rw [e,show 3*(1+4^h*B)-2=1+3*(4^h*B) by omega]
  apply Rest28Triple.normalize
  rw [show 1+3^h*B=2*(4*s) by omega]
  exact Rest28Recursive.evenEnd (by omega) (VariableK16.sound d)

theorem transfer (w : Nat) (g : Guard w) (get : Rest28Triple.Get (a+ad*w)) :
    Transfer (a+ad*w) :=
  Rest28Triple.route w (bridge g) get


theorem allWords (h l : Nat) (ls : List Nat) (hl : 2 ≤ l) (ok : ∀ j ∈ ls, 1 ≤ j) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^h*8*stride (l::ls)*u;
      (∃ B s, Domain w h (l::ls) B s) ∧
      (Rest28Triple.Get (a+ad*w) → Transfer (a+ad*w)) := by
  have pos : ∀ j ∈ l::ls, 1 ≤ j := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hs
    · omega
    · exact ok j hs
  obtain ⟨w₀,p⟩ := crt h (l::ls) hl pos
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,s,d⟩ := p u
  exact ⟨⟨B,s,d⟩,transfer _ ⟨h,l::ls,B,s,d⟩⟩

end Rest28Variable
