import Mer452

namespace Mer455

def B : Nat := 2^61
def C : Nat := 3072
abbrev Label := Fin 9 × Bool

def price (e : Label) (d : Bool) := Mer452.price e.1 (xor d e.2)

def Cap (n X : Nat) := (B-1)*X+C ≤ C*B^n

def At (X t a : Nat) := ∃ p s, X=p*B^(t+1)+a*B^t+s ∧ Cap t s

def Good (n F0 F1 : Nat) :=
  Cap n F0 ∧ Cap n F1 ∧ ∀ r t : Nat, r+1+t=n →
    ∃ e : Label, At F0 t (price e false) ∧ At F1 t (price e true)

theorem empty : Good 0 0 0 := by
  refine ⟨by simp [Cap],by simp [Cap],?_⟩
  intro r t h
  omega

theorem singleCap (e : Label) (d : Bool) : Cap 1 (price e d) := by
  have h : price e d ≤ C :=
    Nat.le_trans (Mer452.dictionary e.1 (xor d e.2)).2.1 (by decide)
  unfold Cap
  rw [Nat.pow_one]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) C)
    (by decide)

theorem singleAt (a : Nat) : At a 0 a :=
  ⟨0,0,by simp,empty.1⟩

theorem leaf (e : Label) : Good 1 (price e false) (price e true) := by
  refine ⟨singleCap e false,singleCap e true,?_⟩
  intro r t h
  have : t=0 := by omega
  subst t
  exact ⟨e,singleAt _,singleAt _⟩

theorem capAppend {n m X Y : Nat} (hx : Cap n X) (hy : Cap m Y) :
    Cap (n+m) (X*B^m+Y) := by
  unfold Cap at *
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.pow_add,← Nat.mul_assoc C]
  exact Nat.le_trans (Nat.add_le_add_left hy _)
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hx)

theorem high {X Y m t a : Nat} (hx : At X t a) (hy : Cap m Y) :
    At (X*B^m+Y) (t+m) a := by
  obtain ⟨p,s,eq,hs⟩ := hx
  refine ⟨p,s*B^m+Y,?_,capAppend hs hy⟩
  rw [eq,Nat.add_mul,Nat.add_mul,show t+m+1=t+1+m by omega,
    Nat.pow_add B (t+1),Nat.pow_add B t m,← Nat.mul_assoc p,← Nat.mul_assoc a,Nat.add_assoc _ (s*B^m)]

theorem low {Y m t a : Nat} (X : Nat) (hy : At Y t a) (ht : t<m) :
    At (X*B^m+Y) t a := by
  obtain ⟨p,s,eq,hs⟩ := hy
  refine ⟨X*B^(m-(t+1))+p,s,?_,hs⟩
  rw [eq,Nat.add_mul, Nat.mul_assoc X, ← Nat.pow_add, Nat.sub_add_cancel ht,
    Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

theorem append {n m X0 X1 Y0 Y1 : Nat} (hx : Good n X0 X1) (hy : Good m Y0 Y1) :
    Good (n+m) (X0*B^m+Y0) (X1*B^m+Y1) := by
  refine ⟨capAppend hx.1 hy.1,capAppend hx.2.1 hy.2.1,?_⟩
  intro r t eq
  by_cases ht : t<m
  · obtain ⟨e,h0,h1⟩ := hy.2.2 (m-(t+1)) t (by omega)
    exact ⟨e,low _ h0 ht,low _ h1 ht⟩
  · obtain ⟨e,h0,h1⟩ := hx.2.2 r (t-m) (by omega)
    have h := high h0 hy.1
    have g := high h1 hy.2.1
    rw [Nat.sub_add_cancel (by omega : m≤t)] at h g
    exact ⟨e,h,g⟩

def pack (d : Bool) : List Label → Nat
  | [] => 0
  | e::es => price e d * B^es.length + pack d es

theorem packed (es : List Label) : Good es.length (pack false es) (pack true es) := by
  induction es with
  | nil => exact empty
  | cons e es ih =>
    rw [List.length_cons,Nat.add_comm es.length 1,pack,pack]
    exact append (leaf e) ih

end Mer455
