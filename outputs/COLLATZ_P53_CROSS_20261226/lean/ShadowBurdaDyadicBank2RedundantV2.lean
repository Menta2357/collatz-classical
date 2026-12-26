import ShadowBurdaDyadicGapAsyncV2
namespace ShadowBurdaDyadicBank2RedundantV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapRouterBank (Paid)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def oldOK (r f : PairRow) : Bool :=
  decide ((2*r.root.a)%f.root.d=f.root.a ∧ (2*r.root.d)%f.root.d=0)
def retA (r : PairRow) (h : Nat) := (2*r.root.a)/4^h
def retD (r : PairRow) (h : Nat) := (2*r.root.d)/4^h
def returnOK (r : PairRow) (h : Nat) (f : PairRow) : Bool :=
  decide (2*r.root.a=4^h*retA r h ∧ 2*r.root.d=4^h*retD r h ∧
    (3^h*retA r h)%f.root.d=f.root.a ∧ (3^h*retD r h)%f.root.d=0)
def quaA (r : PairRow) (h : Nat) := ((r.root.a-1)/2)/4^h
def quaD (r : PairRow) (h : Nat) := (r.root.d/2)/4^h
def quarterOK (r : PairRow) (h : Nat) (f : ShadowBurdaGroup1Minus1.PairRow) : Bool :=
  decide (r.root.a=2*(4^h*quaA r h)+1 ∧ r.root.d=2*(4^h*quaD r h) ∧
    (3^h*quaA r h)%f.root.d=f.root.a ∧ (3^h*quaD r h)%f.root.d=0)
def heights : List Nat := [0,1,2,3,4]
def valid (r : PairRow) : Bool :=
  ShadowBurdaDyadicOddPort.rows.any (oldOK r) ||
  heights.any (fun h => ShadowBurdaDyadicOddPort.rows.any (returnOK r h)) ||
  heights.any (fun h => ShadowBurdaAdjacentEvenV2.rows.any (quarterOK r h))
theorem allOK : ShadowBurdaGroup1Minus2.pairs.all valid=true := by decide +kernel
private theorem affineMem (f : Prog) (A D t : Nat) (ha : A%f.d=f.a) (hd : D%f.d=0) :
    ∃ s, A+D*t=f.at s := by
  have E := Nat.mod_add_div A f.d
  have F := Nat.mod_add_div D f.d
  rw [ha] at E
  rw [hd,Nat.zero_add] at F
  refine ⟨A/f.d+(D/f.d)*t,?_⟩
  calc
    A+D*t = (f.a+f.d*(A/f.d))+(f.d*(D/f.d))*t := by rw [E,F]
    _ = f.at (A/f.d+(D/f.d)*t) := by simp only [Prog.at,Nat.mul_add,Nat.mul_assoc]; ac_rfl
private theorem old (r f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows) (G : oldOK r f=true) (t : Nat) :
    Paid 3 (4*r.root.at t+1) := by
  obtain ⟨A,D⟩ := of_decide_eq_true G
  obtain ⟨s,E⟩ := affineMem f.root (2*r.root.a) (2*r.root.d) t A D
  have F : 2*r.root.at t=f.root.at s := by
    rw [←E]; simp [Prog.at,Nat.mul_add,Nat.mul_assoc]
  have P := Paid.threeOdd (2*r.root.at t) f fm s F
  rwa [show 2*(2*r.root.at t)+1=4*r.root.at t+1 by omega] at P
private theorem ret (r f : PairRow) (h : Nat) (fm : f∈ShadowBurdaDyadicOddPort.rows) (G : returnOK r h f=true) (t : Nat) :
    Paid 3 (4*r.root.at t+1) := by
  obtain ⟨A,D,B,C⟩ := of_decide_eq_true G
  let b := retA r h+retD r h*t
  have E : 2*r.root.at t=4^h*b := by
    dsimp [Prog.at,b]
    calc
      2*(r.root.a+r.root.d*t)=2*r.root.a+(2*r.root.d)*t := by rw [Nat.mul_add,Nat.mul_assoc]
      _=4^h*retA r h+(4^h*retD r h)*t := by rw [A,D]
      _=4^h*(retA r h+retD r h*t) := by rw [Nat.mul_add,Nat.mul_assoc]
  obtain ⟨s,H⟩ := affineMem f.root (3^h*retA r h) (3^h*retD r h) t B C
  have F : 3^h*b=f.root.at s := by
    rw [←H]; simp [b,Nat.mul_add,Nat.mul_assoc]
  have P := Paid.threeReturn h b f fm s F
  rw [←E,show 2*(2*r.root.at t)+1=4*r.root.at t+1 by omega] at P
  exact P
private theorem qua (r : PairRow) (h : Nat) (f : ShadowBurdaGroup1Minus1.PairRow)
    (fm : f∈ShadowBurdaAdjacentEvenV2.rows) (G : quarterOK r h f=true) (t : Nat) :
    Paid 3 (4*r.root.at t+1) := by
  obtain ⟨A,D,B,C⟩ := of_decide_eq_true G
  let b := quaA r h+quaD r h*t
  have E : r.root.at t=2*(4^h*b)+1 := by
    dsimp [Prog.at,b]
    rw [A,D,Nat.mul_add]
    simp only [Nat.mul_assoc]
    omega
  obtain ⟨s,H⟩ := affineMem f.root (3^h*quaA r h) (3^h*quaD r h) t B C
  have F : 3^h*b=f.root.at s := by
    rw [←H]; simp [b,Nat.mul_add,Nat.mul_assoc]
  have P := Paid.threeQuarter h b f fm s F
  rw [E,show 4*(2*(4^h*b)+1)+1=8*(4^h*b)+5 by omega]
  exact P
theorem paid (r : PairRow) (rm : r∈ShadowBurdaGroup1Minus2.pairs) (t : Nat) :
    Paid 3 (4*r.root.at t+1) := by
  have H := List.all_eq_true.mp allOK r rm
  simp only [valid,Bool.or_eq_true] at H
  rcases H with (A|A)|A
  · obtain ⟨f,fm,F⟩ := List.any_eq_true.mp A
    exact old r f fm F t
  · obtain ⟨h,_,B⟩ := List.any_eq_true.mp A
    obtain ⟨f,fm,F⟩ := List.any_eq_true.mp B
    exact ret r f h fm F t
  · obtain ⟨h,_,B⟩ := List.any_eq_true.mp A
    obtain ⟨f,fm,F⟩ := List.any_eq_true.mp B
    exact qua r h f fm F t
end ShadowBurdaDyadicBank2RedundantV2
