import Std
namespace R370Multi
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- The two physical values and their slopes are natural. Only their offset is signed.
def T (x : Nat) := if x%2=1 then (3*x+1)/2 else x/2
def iter (x : Nat) : Nat → Nat
 | 0 => x
 | n+1 => T (iter x n)
abbrev Bit := Fin 2

structure State where
  d : Nat
  B : Int
  deriving Repr, DecidableEq

def p (d : Nat) : Int := ↑((3:Nat)^d)
def Rel (s : State) (x y : Nat) : Prop := (y:Int)=p s.d*(x:Int)+s.B
def Canon (s : State) : Prop := s.d=0 → 0≤s.B
def second (s : State) (e : Nat) := ((s.B+(e:Int))%2).toNat
def num (s : State) (e f : Nat) : Int :=
  p f*s.B + (f:Int) - p (s.d+f-e)*(e:Int)

-- Order by slope. At equal slopes the smaller physical intercept comes first.
def normalize (q : Nat) (c : Int) : State :=
  if q=0 ∧ c<0 then ⟨0,-c⟩ else ⟨q,c⟩
def child (s : State) (e : Nat) : State :=
  let f := second s e
  if s.d+f<e then ⟨1,(1-3*s.B)/2⟩
  else normalize (s.d+f-e) (num s e f/2)
def flip (s : State) (e : Nat) : Prop :=
  let f := second s e
  s.d+f<e ∨ (s.d+f=e ∧ num s e f/2<0)
instance flipDec (s : State) (e : Nat) : Decidable (flip s e) := by unfold flip; infer_instance

def inside (s : State) : Bool := decide (s.d≤12 ∧ -131072≤s.B ∧ s.B≤131072)
def hit (s : State) : Bool := decide (s=⟨0,0⟩)

theorem odd3 (d : Nat) : 3^d%2=1 := by
  rw [Nat.pow_mod]; change (1:Nat)^d%2=1; rw [Nat.one_pow]
theorem pAdd (d k : Nat) : p (d+k)=p d*p k := by
  unfold p; rw [Nat.pow_add,Int.natCast_mul]
theorem second_ok {s : State} {x y : Nat} (h : Rel s x y) :
    second s (x%2)=y%2 := by
  have P : p s.d%2=1 := by have := odd3 s.d; unfold p; omega
  unfold Rel at h
  have Q : (p s.d*(x:Int))%2=(x:Int)%2 := by
    rw [Int.mul_emod,P,Int.one_mul,Int.emod_emod]
  unfold second
  omega

theorem step2 (x : Nat) : 2*(T x:Int)=p (x%2)*(x:Int)+↑(x%2) := by
  unfold T
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h|h
  · rw [h,if_neg (by decide : (0:Nat)≠1), show p 0=1 by rfl]
    omega
  · rw [h,if_pos rfl,show p 1=3 by rfl]
    omega

theorem stepAffine (x v : Nat) : T (x+2*v)=T x+3^(x%2)*v := by
  unfold T
  rw [Nat.add_mul_mod_self_left]
  by_cases h : x%2=1
  · rw [h,if_pos rfl,if_pos rfl,Nat.pow_one]; omega
  · rw [show x%2=0 by omega,if_neg (by decide : (0:Nat)≠1),if_neg (by decide : (0:Nat)≠1),Nat.pow_zero]
    omega

-- Exact numerator, before division. This identity also proves evenness.
theorem nonnegativeQ {s : State} {x y e f : Nat} (h : Rel s x y)
    (ex : x%2=e) (fy : y%2=f) (le : e≤s.d+f) :
    num s e f=2*((T y:Int)-p (s.d+f-e)*(T x:Int)) := by
  let q := s.d+f-e
  have pow : p f*p s.d=p q*p e := by
    rw [←pAdd,←pAdd,show f+s.d=q+e by unfold q; omega]
  have tx := step2 x
  have ty := step2 y
  rw [ex] at tx
  rw [fy] at ty
  unfold Rel at h
  change _=2*((T y:Int)-p q*(T x:Int))
  rw [Int.mul_sub, show 2*(p q*(T x:Int))=p q*(2*(T x:Int)) by ac_rfl,
      tx,ty,h,Int.mul_add,Int.mul_add,←Int.mul_assoc, pow, Int.mul_assoc]
  unfold num
  change p f*s.B+↑f-p q*↑e=_
  omega

theorem negativeQ {s : State} {x y e f : Nat} (h : Rel s x y)
    (ex : x%2=e) (fy : y%2=f) (lt : s.d+f<e) :
    s.d=0 ∧ f=0 ∧ e=1 ∧ 1-3*s.B=2*((T x:Int)-3*(T y:Int)) := by
  have hd : s.d=0 := by omega
  have hf : f=0 := by omega
  have he : e=1 := by omega
  refine ⟨hd,hf,he,?_⟩
  have tx := step2 x
  have ty := step2 y
  unfold Rel at h
  rw [hd,show p 0=1 by rfl] at h
  rw [ex,he,show p 1=3 by rfl] at tx
  rw [fy,hf,show p 0=1 by rfl] at ty
  omega

theorem childCanonical (s : State) (e : Nat) : Canon (child s e) := by
  unfold child Canon normalize
  dsimp only
  split
  · simp
  · split <;> simp only <;> omega

theorem childStep {s : State} {x y a b : Nat} (h : Rel s x y) (slope : b=3^s.d*a) :
    let e := x%2
    let f := y%2
    let c := child s e
    let ax := 3^e*a
    let by' := 3^f*b
    if flip s e then Rel c (T y) (T x) ∧ ax=3^c.d*by'
    else Rel c (T x) (T y) ∧ by'=3^c.d*ax := by
  have sec := second_ok h
  dsimp only
  by_cases neg : s.d+y%2<x%2
  · have H := negativeQ h rfl rfl neg
    rw [if_pos (show flip s (x%2) from Or.inl (by rw [sec]; exact neg))]
    unfold child
    dsimp only
    rw [sec,if_pos neg]
    constructor
    · change (T x:Int)=3*(T y:Int)+(1-3*s.B)/2
      omega
    · change 3^(x%2)*a=3^1*(3^(y%2)*b)
      rw [H.2.2.1,H.2.1,slope,H.1,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  · have le := Nat.le_of_not_gt neg
    let q := s.d+y%2-x%2
    let C := num s (x%2) (y%2)/2
    have H := nonnegativeQ h rfl rfl le
    have E : (T y:Int)=p q*(T x:Int)+C := by
      unfold C q
      rw [H]
      omega
    have G : 3^(y%2)*b=3^q*(3^(x%2)*a) := by
      rw [slope,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,
          show y%2+s.d=q+x%2 by unfold q; omega]
    have cc : child s (x%2)=normalize q C := by
      unfold child; dsimp only; rw [sec,if_neg neg]
    have ff : flip s (x%2) ↔ q=0 ∧ C<0 := by
      unfold flip; dsimp only; rw [sec]; unfold q C; omega
    rw [cc]
    by_cases sw : q=0 ∧ C<0
    · rw [if_pos (ff.mpr sw),normalize,if_pos sw]
      rw [sw.1,show p 0=1 by rfl] at E
      rw [sw.1,Nat.pow_zero,Nat.one_mul] at G
      constructor
      · change (T x:Int)=1*(T y:Int)+ -C
        omega
      · change 3^(x%2)*a=3^0*(3^(y%2)*b)
        rw [Nat.pow_zero,Nat.one_mul,G]
    · rw [if_neg (mt ff.mp sw),normalize,if_neg sw]
      exact ⟨E,G⟩

end R370Multi
