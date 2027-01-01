import RecursiveK16

namespace QAutomaton
open Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open RecursiveK16 (Q E)
set_option maxHeartbeats 600000

structure State where
  d : Nat
  e : Int
  deriving DecidableEq, Repr

def initial : State := ⟨3,-1⟩
def hit : State := ⟨0,0⟩
def F (x : Nat) := orbit x 1

def Rel (a : State) (x y : Nat) := (y:Int) = 3^a.d * (x:Int) + a.e
def other (a : State) (b : Bool) : Nat := (((b.toNat:Int)+a.e)%2).toNat
def swap (a : State) (b : Bool) : Prop := a.d+other a b < b.toNat
instance (a : State) (b : Bool) : Decidable (swap a b) := inferInstanceAs (Decidable (a.d+other a b < b.toNat))

def step (a : State) (b : Bool) : State :=
  let p := b.toNat
  let q := other a b
  if swap a b then ⟨1,(1-3*a.e)/2⟩ else
    let D := a.d+q-p
    ⟨D,(3^q*a.e+(q:Int)-3^D*(p:Int))/2⟩

private theorem odd3 (d : Nat) : ((3:Int)^d)%2=1 := by
  induction d with
  | zero => decide
  | succ d ih => rw [Int.pow_succ]; omega

theorem parity {a : State} {b : Bool} {x y : Nat} (rel : Rel a x y) (p : x%2=b.toNat) :
    y%2=other a b := by
  have r : (y:Int)%2=((x:Int)+a.e)%2 := by
    unfold Rel at rel
    rw [rel,Int.add_emod,Int.mul_emod,odd3,Int.one_mul,Int.emod_emod,← Int.add_emod]
  unfold other
  have h : (x:Int)%2=(b.toNat:Int) := by omega
  rw [Int.add_emod,h] at r
  rw [Int.add_emod (b.toNat:Int) a.e]
  have hb : (b.toNat:Int)%2=b.toNat := by cases b <;> decide
  rw [hb]
  omega

private theorem onePow : (3:Int)^1=3 := by decide
private theorem powAdd (a b : Nat) : (3:Int)^(a+b)=3^a*3^b := by
  induction b with
  | zero => rw [Nat.add_zero,Int.pow_zero,Int.mul_one]
  | succ b ih =>
    rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ,Int.mul_assoc]

private theorem physical (x p : Nat) (e : x%2=p) :
    2*(F x:Int)=3^p*(x:Int)+(p:Int) := by
  unfold F
  simp only [TerrasClock.orbit,TerrasClock.shortcut]
  by_cases a : p=0
  · rw [a,if_neg (by omega)]
    simp only [Int.pow_zero,Int.one_mul,Int.natCast_zero]
    omega
  · have u : p=1 := by omega
    rw [u,if_pos (by omega)]
    simp only [onePow,Int.natCast_one]
    omega

theorem swapCase {a : State} {b : Bool} (g : swap a b) :
    a.d=0 ∧ b.toNat=1 ∧ other a b=0 := by
  unfold swap at g
  have : b.toNat ≤ 1 := by cases b <;> decide
  omega

private theorem fixed {x y p q d D : Nat} {e : Int} (rel : (y:Int)=3^d*(x:Int)+e)
    (px : x%2=p) (qy : y%2=q) (balance : D+p=d+q) :
    (F y:Int) = 3^D*(F x:Int)+(3^q*e+(q:Int)-3^D*(p:Int))/2 := by
  have left := congrArg (fun z : Int => 3^D*z) (physical x p px)
  dsimp only at left
  rw [Int.mul_add,← Int.mul_assoc (3^D) (3^p),← powAdd,balance,
      show (3:Int)^D*(2*F x)=2*(3^D*F x) by ac_rfl] at left
  have right := physical y q qy
  rw [rel,Int.mul_add,← Int.mul_assoc (3^q) (3^d),← powAdd,Nat.add_comm q d] at right
  omega

theorem transition {a : State} {b : Bool} {x y : Nat} (rel : Rel a x y) (p : x%2=b.toNat) :
    if swap a b then Rel (step a b) (F y) (F x) else Rel (step a b) (F x) (F y) := by
  have q := parity rel p
  by_cases g : swap a b
  · rw [if_pos g]
    obtain ⟨d0,p1,q0⟩ := swapCase g
    rw [p1] at p
    rw [q0] at q
    have X := physical x 1 p
    have Y := physical y 0 q
    unfold Rel at rel ⊢
    rw [d0,Int.pow_zero,Int.one_mul] at rel
    simp only [onePow,Int.pow_zero,Int.natCast_one,Int.natCast_zero,Int.one_mul] at X Y
    simp only [step,if_pos g,onePow]
    omega
  · rw [if_neg g]
    unfold Rel
    simp only [step,if_neg g]
    apply fixed rel p q
    unfold swap at g
    omega

def run (a : State) : List Bool → State
  | [] => a
  | b::bs => run (step a b) bs

def Tracks (a : State) (x y : Nat) : List Bool → Prop
  | [] => True
  | b::bs => x%2=b.toNat ∧
    if swap a b then Tracks (step a b) (F y) (F x) bs
    else Tracks (step a b) (F x) (F y) bs

theorem meet {a : State} {x y : Nat} {bs : List Bool}
    (rel : Rel a x y) (g : Tracks a x y bs) (ok : run a bs=hit) :
    orbit x bs.length = orbit y bs.length := by
  induction bs generalizing a x y with
  | nil =>
    change a=hit at ok
    subst a
    simp only [Rel,hit,Int.pow_zero,Int.one_mul,Int.add_zero] at rel
    change x=y
    omega
  | cons b bs ih =>
    rw [Tracks] at g
    obtain ⟨p,z⟩ := g
    have r := transition rel p
    rw [run] at ok
    rw [List.length_cons,Nat.add_comm, TerrasClock.orbit_add,TerrasClock.orbit_add y]
    by_cases sw : swap a b
    · rw [if_pos sw] at r z
      exact (ih r z ok).symm
    · rw [if_neg sw] at r z
      exact ih r z ok

theorem initialRel {s : Nat} (hs : 0<s) : Rel initial s (27*s-1) := by
  change ((27*s-1:Nat):Int)=27*(s:Int)+(-1)
  omega

theorem sound {s : Nat} {bs : List Bool} (hs : 0<s)
    (track : Tracks initial s (27*s-1) bs) (ok : run initial bs=hit) : Q s := by
  have m := meet (initialRel hs) track ok
  have mid : Converges (27*s-1) ↔ Converges s :=
    (converges_shift (27*s-1) bs.length).symm.trans
      ((iff_of_eq (congrArg Converges m.symm)).trans (converges_shift s bs.length))
  have a : Converges (11+12*(s-1)) ↔ Converges (26+27*(s-1)) :=
    ⟨shift_meet ⟨11,12⟩ 2 ⟨26,27⟩ 0 (by decide +kernel) (s-1),
     shift_meet ⟨26,27⟩ 0 ⟨11,12⟩ 2 (by decide +kernel) (s-1)⟩
  have b : Converges (1+1*(s-1)) ↔ Converges (4+4*(s-1)) :=
    ⟨shift_meet ⟨1,1⟩ 0 ⟨4,4⟩ 2 (by decide +kernel) (s-1),
     shift_meet ⟨4,4⟩ 2 ⟨1,1⟩ 0 (by decide +kernel) (s-1)⟩
  rw [show 11+12*(s-1)=3*(4*s)-1 by omega,show 26+27*(s-1)=27*s-1 by omega] at a
  rw [show 1+1*(s-1)=s by omega,show 4+4*(s-1)=4*s by omega] at b
  exact a.trans (mid.trans b)

end QAutomaton
