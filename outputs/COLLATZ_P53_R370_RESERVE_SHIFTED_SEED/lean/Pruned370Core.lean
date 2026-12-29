import Std
namespace Pruned370
set_option maxHeartbeats 6000000
def step (x : Nat) : Nat := if x%2=1 then (3*x+1)/2 else x/2
def orbit (n : Nat) : Nat → Nat
 | 0 => n
 | k+1 => orbit (step n) k
def Conv (n : Nat) : Prop := ∃ k, orbit n k=1
def Transfer (i : Nat) : Prop := Conv (3*i+2) → Conv (27*i+20)
theorem conv_step (n : Nat) : Conv (step n) ↔ Conv n := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+1,h⟩
  · rintro ⟨k,h⟩
    cases k with
    | zero =>
      have E : n=1 := h
      subst n
      exact ⟨1,by decide⟩
    | succ k => exact ⟨k,h⟩
theorem conv_shift (n k : Nat) : Conv (orbit n k) ↔ Conv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact (ih (step n)).trans (conv_step n)
structure Prog where
 a : Nat
 d : Nat
 deriving DecidableEq, Repr
def Prog.eval (p : Prog) (v : Nat) := p.a+p.d*v
def nxt (p : Prog) : Prog :=
  if p.a%2=1 then ⟨(3*p.a+1)/2,3*(p.d/2)⟩ else ⟨p.a/2,p.d/2⟩
theorem nxt_sound (p : Prog) (even : p.d%2=0) (v : Nat) :
    step (p.eval v)=(nxt p).eval v := by
  rcases p with ⟨a,d⟩
  dsimp only [Prog.eval] at *
  have E : d*v=2*(d/2*v) := by
    calc
      d*v=(2*(d/2))*v := congrArg (fun z=>z*v) (by omega)
      _=2*(d/2*v) := Nat.mul_assoc _ _ _
  by_cases odd : a%2=1
  · have H : (a+d*v)%2=1 := by omega
    simp only [step,nxt,Prog.eval,H,odd,if_pos,Nat.mul_assoc]
    omega
  · have H : ¬(a+d*v)%2=1 := by omega
    simp [step,nxt,Prog.eval,H,odd]
    omega
def trace : Nat → Prog → Option Prog
  | 0,p => some p
  | k+1,p => if p.d%2=0 then trace k (nxt p) else none
theorem trace_sound (k : Nat) (p q : Prog) (h : trace k p=some q) (v : Nat) :
    orbit (p.eval v) k=q.eval v := by
  induction k generalizing p with
  | zero =>
    simp [trace] at h
    subst q
    rfl
  | succ k ih =>
    simp only [trace] at h
    split at h
    next even =>
      change orbit (step (p.eval v)) k=q.eval v
      rw [nxt_sound p even v]
      exact ih (nxt p) h
    next => contradiction
def meet (p : Prog) (k : Nat) (q : Prog) (l : Nat) : Bool :=
  match trace k p,trace l q with
  | some A,some B => decide (A=B)
  | _,_ => false
theorem meet_sound (p : Prog) (k : Nat) (q : Prog) (l : Nat)
    (ok : meet p k q l=true) (v : Nat) :
    orbit (p.eval v) k=orbit (q.eval v) l := by
  unfold meet at ok
  split at ok
  next A B hA hB =>
    have e : A=B:=of_decide_eq_true ok
    subst B
    exact (trace_sound k p A hA v).trans (trace_sound l q A hB v).symm
  next => contradiction
theorem meet_conv (p : Prog) (k : Nat) (q : Prog) (l : Nat)
    (ok : meet p k q l=true) (v : Nat) : Conv (q.eval v) → Conv (p.eval v) := by
  intro H
  apply (conv_shift _ k).mp
  rw [meet_sound p k q l ok v]
  exact (conv_shift _ l).mpr H
def xp (s : Prog) : Prog := ⟨81*s.a+2,81*s.d⟩
def yp (s : Prog) : Prog := ⟨729*s.a+20,729*s.d⟩
theorem xp_eval (s : Prog) (v : Nat) : (xp s).eval v=3*(27*s.eval v)+2 := by
  simp only [xp,Prog.eval,Nat.mul_add,Nat.mul_assoc]
  omega
theorem yp_eval (s : Prog) (v : Nat) : (yp s).eval v=27*(27*s.eval v)+20 := by
  simp only [yp,Prog.eval,Nat.mul_add,Nat.mul_assoc]
  omega
structure Hop where
  param : Prog
  f : Nat
  ly : Nat
  lx : Nat
  next : Prog
  rev : Nat
  deriving Repr
def PathOK (p target : Prog) (last dest : Nat) : List Hop → Bool
  | [] => meet p last target dest
  | h::hs => meet p h.f (yp h.param) h.ly &&
      meet (xp h.param) h.lx h.next h.rev &&
      PathOK h.next target last dest hs
def PathUses (hs : List Hop) (s : Nat) : Prop := ∃ h ∈ hs, ∃ v, s=h.param.eval v
theorem path_sound (p target : Prog) (last dest : Nat) (hs : List Hop)
    (ok : PathOK p target last dest hs=true) (v : Nat)
    (tests : ∀ h ∈ hs, Transfer (27*h.param.eval v)) :
    Conv (target.eval v) → Conv (p.eval v) := by
  induction hs generalizing p with
  | nil => exact meet_conv p last target dest ok v
  | cons h hs ih =>
    simp only [PathOK,Bool.and_eq_true] at ok
    obtain ⟨⟨hy,hx⟩,rest⟩:=ok
    intro ht
    have hn:=ih h.next rest (fun g hg=>tests g (List.mem_cons_of_mem _ hg)) ht
    have cx:=meet_conv (xp h.param) h.lx h.next h.rev hx v hn
    rw [xp_eval] at cx
    have cy:=tests h (List.mem_cons_self ..) cx
    have Y : Conv ((yp h.param).eval v) := by rwa [yp_eval]
    exact meet_conv p h.f (yp h.param) h.ly hy v Y
structure Row where
  target : Prog
  last : Nat
  dest : Nat
  path : List Hop
  deriving Repr
def rowOK (p : Prog) (r : Row) : Bool :=
  decide (0<r.target.a ∧ r.target.a<p.a ∧ 0<r.target.d ∧ r.target.d≤p.d) &&
    PathOK p r.target r.last r.dest r.path
def Descent (a d : Nat) : Prop := ∀ v, ∃ m, 0<m ∧ m<a+d*v ∧ (Conv m → Conv (a+d*v))
inductive Tree where
  | leaf (r : Row)
  | fork (left right : Tree)
  deriving Repr
def treeOK (a d : Nat) : Tree → Bool
  | .leaf r => rowOK ⟨a,d⟩ r
  | .fork l r => treeOK a (2*d) l && treeOK (a+d) (2*d) r
def TreeUses : Tree → Nat → Prop
  | .leaf r,s => PathUses r.path s
  | .fork l r,s => TreeUses l s ∨ TreeUses r s
def LocalTest (t : Tree) : Prop := ∀ s, TreeUses t s → Transfer (27*s)
theorem row_sound (p : Prog) (r : Row) (ok : rowOK p r=true)
    (tests : LocalTest (.leaf r)) : Descent p.a p.d := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ha,hb,hd,he⟩,hp⟩:=ok
  intro v
  refine ⟨r.target.eval v,?_,?_,path_sound p r.target r.last r.dest r.path hp v ?_⟩
  · unfold Prog.eval; omega
  · exact Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right v he)
  · intro h mem
    exact tests _ ⟨h,mem,v,rfl⟩
theorem glue {a d : Nat} (hl : Descent a (2*d)) (hr : Descent (a+d) (2*d)) : Descent a d := by
  intro v
  by_cases e : v%2=0
  · have eq : a+d*v=a+(2*d)*(v/2) := by
      conv => lhs; rw [show v=2*(v/2) by omega]
      rw [← Nat.mul_assoc,Nat.mul_comm d 2]
    rw [eq]
    exact hl (v/2)
  · have eq : a+d*v=a+d+(2*d)*(v/2) := by
      conv => lhs; rw [show v=1+2*(v/2) by omega]
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm d 2,Nat.add_assoc]
    rw [eq]
    exact hr (v/2)
theorem tree_sound (a d : Nat) (t : Tree) (ok : treeOK a d t=true)
    (tests : LocalTest t) : Descent a d := by
  induction t generalizing a d with
  | leaf r => exact row_sound ⟨a,d⟩ r ok tests
  | fork l r il ir =>
    simp only [treeOK,Bool.and_eq_true] at ok
    exact glue (il _ _ ok.1 (fun s h => tests s (.inl h))) (ir _ _ ok.2 (fun s h => tests s (.inr h)))
theorem full (covered : Descent 3 4) : ∀ n : Nat, 0<n → Conv n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos
    by_cases one : n=1
    · subst n
      exact ⟨0,rfl⟩
    · by_cases even : n%2=0
      · have step1 : orbit n 1=n/2 := by simp [orbit,step];omega
        apply (conv_shift n 1).mp
        rw [step1]
        exact ih _ (by omega) (by omega)
      · by_cases q : n%4=1
        · have step2 : orbit n 2=(3*n+1)/4 := by
            simp only [orbit,step]
            have odd : n%2=1 := by omega
            rw [if_pos odd]
            have ev : (3*n+1)/2%2≠1 := by omega
            rw [if_neg ev]
            omega
          apply (conv_shift n 2).mp
          rw [step2]
          exact ih _ (by omega) (by omega)
        · have eq : n=3+4*(n/4) := by omega
          obtain ⟨m,hm,lt,imp⟩:=covered (n/4)
          rw [←eq] at lt imp
          exact imp (ih _ lt hm)
#print axioms trace_sound
#print axioms path_sound
#print axioms tree_sound
#print axioms full
end Pruned370
