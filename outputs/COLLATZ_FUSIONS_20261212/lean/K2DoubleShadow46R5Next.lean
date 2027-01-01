import K2DoubleShadow46R5Complement

namespace K2DoubleShadow46R5Next

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Variable620
open K2DoubleShadow46R5Complement (a q u zEven zOdd OutsideSix)

def h (e : Fin 2) (s : Nat) := 2+(e.val+128*s)

theorem activation (e : Fin 2) (s : Nat) :
    K2DoubleShadow46.x (a (h e s))+1=2^5*q (h e s) ∧ q (h e s)%2=1 ∧
    K2DoubleShadow46.g 5 (q (h e s))%256=(183+194*e.val)%256 ∧
    LowRank (u (h e s)) ∧ Eligible65 (u (h e s)) := by
  obtain ⟨entry, odd⟩ := K2DoubleShadow46R5Complement.entry (h e s)
  obtain ⟨rank, eligible⟩ := K2DoubleShadow46R5Complement.origin (h e s)
  refine ⟨entry,odd,?_,rank,eligible⟩
  rw [K2DoubleShadow46R5Complement.phaseOf]
  unfold h
  omega

theorem original (e : Fin 2) (s : Nat) :
    K2DoubleShadow46.t (a (h e s))=9437+4096*e.val+524288*s ∧
    u (h e s)=Base65K2.originalIndex (K2DoubleShadow46.t (a (h e s))) ∧
    Y (u (h e s))=K2DoubleShadow46.y (a (h e s)) := by
  obtain ⟨parameter, ident, price⟩ := K2DoubleShadow46R5Complement.original (h e s)
  refine ⟨?_, ident, price⟩
  rw [parameter]
  unfold h
  omega

private theorem index_injective {a b : Nat} (eq : u a=u b) : a=b := by
  unfold u at eq
  omega

theorem disjoint (e : Fin 2) (s : Nat) :
    OutsideSix (u (h e s)) ∧
    (¬ ∃ j, u (h e s)=K2DoubleShadow46R5Complement.selected j) := by
  have bound := e.isLt
  have guards : (h e s)%8≠0 ∧ (h e s)%128≠35 := by unfold h; omega
  refine ⟨(K2DoubleShadow46R5Complement.outsideSix_iff _).mpr guards, ?_⟩
  rintro ⟨j, eq⟩
  have sameH : h e s=1+128*j := index_injective eq
  clear guards eq
  unfold h at sameH
  omega

theorem classesDisjoint (s t : Nat) : u (h 0 s)≠u (h 1 t) := by
  intro eq
  have sameH := index_injective eq
  change 2+(0+128*s)=2+(1+128*t) at sameH
  omega

theorem historical183 (s : Nat) :
    Path (K2DoubleShadow46.m (a (h 0 s))) 15 (9*zEven (1+64*s)+2) 7 225088
      "EEEEEEOEOOOOOEO" ∧
    Path (Y (u (h 0 s))) 31 (zEven (1+64*s)) 15 1214816620
      "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEO" := by
  rw [show h 0 s=2*(1+64*s) by change 2+(0+128*s)=_; omega]
  exact K2DoubleShadow46R5Complement.evenExit _

theorem historical121 (s : Nat) :
    Path (K2DoubleShadow46.m (a (h 1 s))) 15 (9*zOdd (1+64*s)+2) 6 69568
      "EEEEEEOEOOOOOEE" ∧
    Path (Y (u (h 1 s))) 31 (zOdd (1+64*s)) 14 47024932
      "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEE" := by
  rw [show h 1 s=2*(1+64*s)+1 by change 2+(1+128*s)=_; omega]
  exact K2DoubleShadow46R5Complement.oddExit _

/-- The two phases use the same walks with offset j = e.val + 128*s. -/
def target (j : Nat) := u (2+j)
def p (j : Nat) := 1014434386390 + 440301256704*j
def v (j : Nat) := 5135574081102 + 2229025112064*j
def meeting (j : Nat) := 6499710946397 + 2821109907456*j

theorem indices (j : Nat) :
    16*p j+8=3*target j ∧ 256*v j=243*target j+24 ∧
    p j<target j ∧ v j<target j := by
  unfold p v target u
  omega

private theorem eligibleAtTwo {i : Nat} (parity : i%4=2) (ternary : (i+1)%3≠0) :
    Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, eq⟩
    omega
  · rintro ⟨k, eq⟩
    omega
  · rintro (⟨j,_,_,eq,_,_⟩ | ⟨j,_,_,eq,_,_⟩) <;> omega

theorem auxiliaries (j : Nat) :
    LowRank (p j) ∧ Eligible0 (p j) ∧ LowRank (v j) ∧ Eligible0 (v j) := by
  refine ⟨⟨3,126804298299+55037657088*j,by decide,by omega,?_⟩,
    eligibleAtTwo (by unfold p; omega) (by unfold p; omega),
    ⟨4,320973380069+139314069504*j,by decide,by omega,?_⟩,
    eligibleAtTwo (by unfold v; omega) (by unfold v; omega)⟩
  · unfold p
    simp only [Nat.reducePow]
    omega
  · unfold v
    simp only [Nat.reducePow]
    omega

theorem pathX (j : Nat) : Path (X (target j)) 4 (X (p j)) 1 2 "EOEE" := by
  have base : Path 16230950182250 4 3043303159172 1 2 "EOEE" := by unfold Path; decide +kernel
  rw [show X (target j)=16230950182250+2^4*(440301256704*j) by unfold X target u; omega,
      show X (p j)=3043303159172+3^1*(440301256704*j) by unfold X p; omega]
  exact liftPath base _

theorem pathP (j : Nat) : Path (Y (p j)) 10 (meeting j) 5 878 "EOOEEOOOEE" := by
  have base : Path 27389728432550 10 6499710946397 5 878 "EOOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (p j)=27389728432550+2^10*(11609505792*j) by unfold Y p; omega,
      show meeting j=6499710946397+3^5*(11609505792*j) by unfold meeting; omega]
  exact liftPath base _

theorem pathV (j : Nat) : Path (X (v j)) 6 (meeting j) 3 92 "EEOOEO" := by
  have base : Path 15406722243308 6 6499710946397 3 92 "EEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (v j)=15406722243308+2^6*(104485552128*j) by unfold X v; omega,
      show meeting j=6499710946397+3^3*(104485552128*j) by unfold meeting; omega]
  exact liftPath base _

theorem pathY (j : Nat) : Path (Y (target j)) 8 (Y (v j)) 5 908 "EEOOOOEO" := by
  have base : Path 146078551640252 8 138660500189774 5 908 "EEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (target j)=146078551640252+2^8*(247669456896*j) by unfold Y target u; omega,
      show Y (v j)=138660500189774+3^5*(247669456896*j) by unfold Y v; omega]
  exact liftPath base _

theorem transferOfSmaller (e : Fin 2) (s : Nat)
    (smaller : ∀ i, i<u (h e s) → LowRank i → Eligible0 i → Transfer i) :
    Transfer (u (h e s)) := by
  let j := e.val+128*s
  change Transfer (target j)
  intro hx
  obtain ⟨_,_,pLt,vLt⟩ := indices j
  obtain ⟨pRank,pEligible,vRank,vEligible⟩ := auxiliaries j
  have hp := (converges_shift _ 4).mpr hx
  rw [(pathX j).1] at hp
  have meet := (converges_shift _ 10).mpr (smaller _ pLt pRank pEligible hp)
  rw [(pathP j).1, ← (pathV j).1] at meet
  have hv := smaller _ vLt vRank vEligible ((converges_shift _ 6).mp meet)
  apply (converges_shift _ 8).mp
  rw [(pathY j).1]
  exact hv

theorem transferOfParameter (base : LowResidual0) (e : Fin 2) (t : Nat)
    (phase : t%524288=9437+4096*e.val) : Transfer (Base65K2.originalIndex t) := by
  obtain ⟨ht, ident, _⟩ := original e (t/524288)
  have eq : t=K2DoubleShadow46.t (a (h e (t/524288))) := by omega
  rw [eq, ← ident]
  exact transferOfSmaller e _ (fun i _ => base i)

end K2DoubleShadow46R5Next
