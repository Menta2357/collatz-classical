import ShadowBurdaDyadicGapRouterBank
namespace ShadowBurdaDyadicGapDisjoint
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicAdjacentNet (phase)
open ShadowBurdaDyadicEvenNet (uniqueRows)
open ShadowBurdaDyadicQuadOddNegativeDisjointV2 (sameBase)
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
def Fresh (p : Nat) : Prop := ∀ f : PairRow, f∈ShadowBurdaDyadicOddPort.rows → ∀ s : Nat, p≠2*f.root.at s+1
theorem sameSep (r f : Row) (rm : r∈entries) (fm : f∈entries) (n s : Nat)
    (eq : r.e.root.at n=f.e.root.at s) : r.sep=f.sep := by
  have ep := congrArg (fun x : Nat=>x%2048) eq
  change r.e.root.at n%2048=f.e.root.at s%2048 at ep
  rw [phase r rm n,phase f fm s] at ep
  have H := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp uniqueRows r rm) f fm)
  exact (H.resolve_left (by omega)).1
private theorem valuationLower (j k u v : Nat) (lt : j<k) (odd : u%2=1)
    (E : 2^j*u=2^k*v) : False := by
  have P : (2:Nat)^k=2^j*(2*2^(k-j-1)) := by
    rw [Nat.mul_comm 2,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
  rw [P,Nat.mul_assoc] at E
  have G := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) E
  rw [Nat.mul_assoc] at G
  omega
theorem oddUnique (j k u v : Nat) (ou : u%2=1) (ov : v%2=1)
    (E : 2^j*u=2^k*v) : j=k ∧ u=v := by
  have jk : j=k := by
    rcases Nat.lt_trichotomy j k with lt|eq|gt
    · exact (valuationLower j k u v lt ou E).elim
    · exact eq
    · exact (valuationLower k j v u gt ov E.symm).elim
  rw [←jk] at E
  exact ⟨jk,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) E⟩
theorem sameP (r f : Row) (rm : r∈entries) (fm : f∈entries)
    (n s j k u v p q : Nat) (E : r.e.base.at n+1=2^j*u) (ou : u%2=1)
    (F : 3*u+1=2^(r.sep-j)*p) (E' : f.e.base.at s+1=2^k*v) (ov : v%2=1)
    (F' : 3*v+1=2^(f.sep-k)*q) (eq : r.e.root.at n=f.e.root.at s) : p=q := by
  have H := sameBase r f rm fm n s eq
  rw [E,E'] at H
  obtain ⟨jk,uv⟩ := oddUnique j k u v ou ov H
  have S := sameSep r f rm fm n s eq
  rw [←uv,←jk,←S,F] at F'
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) F'
theorem notDiv (r f : Row) (rm : r∈entries) (fm : f∈entries) (n s j u b : Nat)
    (hj : j<r.sep) (E : r.e.base.at n+1=2^j*u) (ou : u%2=1)
    (F : f.e.base.at s+1=2^f.sep*b) (eq : r.e.root.at n=f.e.root.at s) : False := by
  have H := sameBase r f rm fm n s eq
  have S := sameSep r f rm fm n s eq
  rw [E,F,←S] at H
  exact valuationLower j r.sep u b hj ou H
theorem notOdd (r : Row) (rm : r∈entries) (n j u : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) : ¬ShadowBurdaDyadicAdjacentNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,p,h,c,eq,F,_,_,_⟩
  exact notDiv r f rm fm n s j u (2*p) hj E ou F eq
theorem notEven (r : Row) (rm : r∈entries) (n j u : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) : ¬ShadowBurdaDyadicEvenNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,h,b,eq,F,_,_,_,_⟩
  exact notDiv r f rm fm n s j u (1+2*(4^h*b)) hj E ou F eq
private theorem sepPos (f : Row) (fm : f∈entries) : 1≤f.sep := by
  have H := List.all_eq_true.mp entryOK f fm
  simp only [Bool.and_eq_true] at H
  exact (of_decide_eq_true H.1.2).2.2.2.1
theorem notPort (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (fresh : Fresh p) : ¬ShadowBurdaDyadicOddNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,t,eq,E',g,gm,b,G⟩
  have A : 3*(4*t+3)+1=2^(f.sep-(f.sep-1))*(6*t+5) := by
    rw [show f.sep-(f.sep-1)=1 by have := sepPos f fm; omega]; simp; omega
  have P := sameP r f rm fm n s j (f.sep-1) u (4*t+3) p (6*t+5) E ou F E' (by omega) A eq
  exact fresh g gm b (by omega)
theorem notOne (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (po : p%2=1) : ¬ShadowBurdaDyadicOddOneNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,t,h,c,eq,E',_,_,_⟩
  have A : 3*(17+32*t)+1=2^(f.sep-(f.sep-1))*(26+48*t) := by
    rw [show f.sep-(f.sep-1)=1 by have := sepPos f fm; omega]; simp; omega
  have P := sameP r f rm fm n s j (f.sep-1) u (17+32*t) p (26+48*t) E ou F E' (by omega) A eq
  omega
theorem notSingle (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (fresh : Fresh p) : ¬ShadowBurdaDyadicSingleOddNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,k,v,t,eq,_,E',ov,F',g,gm,b,G⟩
  have P := sameP r f rm fm n s j k u v p (2*t+1) E ou F E' ov F' eq
  exact fresh g gm b (by omega)
theorem notEvenEnd (r : Row) (rm : r∈entries) (n j u p : Nat)
    (E : r.e.base.at n+1=2^j*u) (ou : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (po : p%2=1) : ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard (r.e.root.at n) := by
  rintro ⟨_,_,f,fm,s,k,v,t,eq,_,E',ov,F',P⟩
  have H := sameP r f rm fm n s j k u v p t E ou F E' ov F' eq
  have even := ShadowBurdaDyadicSingleOddEvenEndNet.paidEven t P
  omega
end ShadowBurdaDyadicGapDisjoint
