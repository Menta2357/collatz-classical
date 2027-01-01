import Base0K63117Neighbors
import CollatzResidualBase0Rank0Phase117

/-! A finite-rank graph of four tagged pair types. Each constructor records
    one guarded template audited by `check_rows.py`; this module proves only
    the common rank and termination of paths that stay inside this graph. -/
namespace A11RankGraph

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

inductive Kind where
  | K (k : Nat)
  | A (x : Nat)
  | D (b : Nat)
  | M (m : Nat)
  deriving DecidableEq

structure State where
  kind : Kind
  reversed : Bool
  deriving DecidableEq

def canonical : Kind → Nat × Nat
  | .K k => (k, 9*k-1)
  | .A x => (x, 3*x-4)
  | .D b => (b+1, b)
  | .M m => (m, 9*m+2)

def oriented (s : State) : Nat × Nat :=
  let p := canonical s.kind
  if s.reversed then (p.2,p.1) else p

def flip (s : State) : State := ⟨s.kind,!s.reversed⟩

theorem oriented_flip (s : State) :
    oriented (flip s) = ((oriented s).2,(oriented s).1) := by
  cases s with
  | mk kind rev => cases rev <;> simp [oriented, flip]

def score (s : State) : Nat :=
  match s.kind with
  | .K k => 3*k
  | .A x => x
  | .D b => 2*b
  | .M m => 2*m

/-- Sixteen guarded internal templates. The two return constructors flip the
    orientation bit; all other constructors preserve it. -/
inductive Step : State → State → Prop where
  | kEven (rev : Bool) (n v kp : Nat) (hv : 0<v) (odd : v%2=1)
      (eq : 2*kp=1+3^(n+1)*v) :
      Step ⟨.K (1+4^(n+1)*v),rev⟩ ⟨.K kp,rev⟩
  | kA (rev : Bool) (k x : Nat) (guard : k%4=3)
      (eq : 4*x=9*k+5) : Step ⟨.K k,rev⟩ ⟨.A x,rev⟩
  | kOdd (rev : Bool) (n v : Nat) (hv : 0<v) (odd : v%2=1) :
      Step ⟨.K (Base0K63117Neighbors.K n v),rev⟩
        ⟨.D (1+Base0K63117Neighbors.T n v),rev⟩
  | aA (rev : Bool) (x xp : Nat) (hx : 2<x) (guard : x%4=2)
      (eq : 4*xp=3*x+2) : Step ⟨.A x,rev⟩ ⟨.A xp,rev⟩
  | aK (rev : Bool) (x k : Nat) (hx : 3≤x) (guard : x%8=0)
      (eq : 8*k=x) : Step ⟨.A x,rev⟩ ⟨.K k,rev⟩
  | aD (rev : Bool) (x b : Nat) (hx : 3≤x) (guard : x%8=4)
      (eq : 8*b+4=3*x) : Step ⟨.A x,rev⟩ ⟨.D b,rev⟩
  | dD (rev : Bool) (b bp : Nat) (hb : 1<b) (guard : b%4=1)
      (eq : 4*bp=3*b+1) : Step ⟨.D b,rev⟩ ⟨.D bp,rev⟩
  | dK (rev : Bool) (b k : Nat) (guard : b%4=3)
      (eq : 4*k=b+1) : Step ⟨.D b,rev⟩ ⟨.K k,rev⟩
  | dM (rev : Bool) (b h u mp : Nat) (hlo : 2≤h) (hhi : h≤6)
      (hu : 0<u) (odd : u%2=1) (entry : b+2=2^h*u)
      (phase : (3^h*u)%4=3) (eq : 4*mp+1=3^(h-1)*u) :
      Step ⟨.D b,rev⟩ ⟨.M mp,!rev⟩
  | mK2 (rev : Bool) (m k : Nat) (guard : m%8=2)
      (eq : 8*k=3*m+2) : Step ⟨.M m,rev⟩ ⟨.K k,rev⟩
  | mKv1 (rev : Bool) (m v k : Nat) (hv : 0<v)
      (entry : m+2=8*v) (phase : v%4=1)
      (eq : 4*k+1=9*v) : Step ⟨.M m,rev⟩ ⟨.K k,rev⟩
  | mDv3 (rev : Bool) (m v b : Nat) (hv : 0<v)
      (entry : m+2=8*v) (phase : v%4=3)
      (eq : 4*b+5=27*v) : Step ⟨.M m,rev⟩ ⟨.D b,rev⟩
  | mM (rev : Bool) (m e v mp : Nat) (elo : 3≤e) (ehi : e≤7)
      (hv : 0<v) (odd : v%2=1) (entry : m+2=2^(e+1)*v)
      (phase : (3^e*v)%4=3) (eq : 4*mp+1=3^(e-1)*v) :
      Step ⟨.M m,rev⟩ ⟨.M mp,!rev⟩
  | mOddK (rev : Bool) (m n v k kp : Nat) (hm : 3<m)
      (oddM : m%2=1) (hv : 0<v) (oddV : v%2=1)
      (join : 2*k=3*m+1) (reserve : k=1+4^(n+1)*v)
      (eq : 2*kp=1+3^(n+1)*v) :
      Step ⟨.M m,rev⟩ ⟨.K kp,rev⟩
  | m23 (rev : Bool) (m k : Nat) (guard : m%64=23)
      (eq : 64*k=27*m+19) : Step ⟨.M m,rev⟩ ⟨.K k,rev⟩
  | m71 (rev : Bool) (m x : Nat) (guard : m%128=71)
      (eq : 128*x=243*m+283) : Step ⟨.M m,rev⟩ ⟨.A x,rev⟩

private theorem powCompare (n : Nat) : 3^n≤4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have a := Nat.mul_le_mul_right 3 ih
      have b : 4^n*3≤4^n*4 := Nat.mul_le_mul_left (4^n) (by decide)
      omega

private theorem oddMDecrease (m n v k kp : Nat) (hm : 3<m)
    (join : 2*k=3*m+1) (reserve : k=1+4^(n+1)*v)
    (eq : 2*kp=1+3^(n+1)*v) : 3*kp<2*m := by
  have cmp : 3^n*v≤4^n*v := Nat.mul_le_mul_right v (powCompare n)
  have left : 4*(3^(n+1)*v)=12*(3^n*v) := by
    rw [Nat.pow_succ, show (12:Nat)=4*3 by decide]
    ac_rfl
  have right : 3*(4^(n+1)*v)=12*(4^n*v) := by
    rw [Nat.pow_succ, show (12:Nat)=3*4 by decide]
    ac_rfl
  have bound : 4*(3^(n+1)*v)≤3*(4^(n+1)*v) := by
    rw [left,right]
    omega
  omega

theorem step_decreases {s t : State} (edge : Step s t) : score t<score s := by
  cases edge with
  | kEven rev n v kp hv odd eq =>
      have cmp : 3^(n+1)*v≤4^(n+1)*v :=
        Nat.mul_le_mul_right v (powCompare (n+1))
      have pos : 0<4^(n+1)*v :=
        Nat.mul_pos (Nat.pow_pos (by decide)) hv
      simp only [score]
      omega
  | kA rev k x guard eq =>
      simp only [score]
      omega
  | kOdd rev n v hv odd =>
      have strong := Base0K63117Neighbors.strictRank n v hv
      simp only [score]
      omega
  | aA rev x xp hx guard eq =>
      simp only [score]
      omega
  | aK rev x k hx guard eq =>
      simp only [score]
      omega
  | aD rev x b hx guard eq =>
      simp only [score]
      omega
  | dD rev b bp hb guard eq =>
      simp only [score]
      omega
  | dK rev b k guard eq =>
      simp only [score]
      omega
  | dM rev b h u mp hlo hhi hu odd entry phase eq =>
      simp only [score]
      have cases : h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega
  | mK2 rev m k guard eq =>
      simp only [score]
      omega
  | mKv1 rev m v k hv entry phase eq =>
      simp only [score]
      omega
  | mDv3 rev m v b hv entry phase eq =>
      simp only [score]
      omega
  | mM rev m e v mp elo ehi hv odd entry phase eq =>
      simp only [score]
      have cases : e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega
  | mOddK rev m n v k kp hm oddM hv oddV join reserve eq =>
      simpa only [score] using oddMDecrease m n v k kp hm join reserve eq
  | m23 rev m k guard eq =>
      simp only [score]
      omega
  | m71 rev m x guard eq =>
      simp only [score]
      omega

inductive Walk : Nat → State → State → Prop where
  | nil (s : State) : Walk 0 s s
  | cons {n : Nat} {s u t : State} (edge : Step s u)
      (tail : Walk n u t) : Walk (n+1) s t

theorem walk_bound {n : Nat} {s t : State} (walk : Walk n s t) :
    score t+n≤score s := by
  induction walk with
  | nil s => simp
  | cons edge tail ih =>
      have dec := step_decreases edge
      omega

theorem no_long_walk {n : Nat} {s t : State} (long : score s<n) :
    ¬Walk n s t := by
  intro walk
  have bound := walk_bound walk
  omega

theorem no_infinite_walk :
    ¬∃ f : Nat → State, ∀ n, Step (f n) (f (n+1)) := by
  rintro ⟨f,edges⟩
  have bound (n : Nat) : score (f n)+n≤score (f 0) := by
    induction n with
    | zero => omega
    | succ n ih =>
        have dec := step_decreases (edges n)
        omega
  have impossible := bound (score (f 0)+1)
  omega

end A11RankGraph
