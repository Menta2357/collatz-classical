import R107Transport

namespace R107Adaptive
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live Restricted NewDown weights522 rows522)
open CollatzResidualBase0Rank0P53Phase55_57_69 (Remaining0 exterior convergence_iff_remaining)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

/-- Only one new edge family, with the original weight table. -/
def rows523 := row :: rows522

theorem count523 : rows523.length = 523 := by rfl

theorem checked523 : rows523.all (AutoRank.check weights522) = true := by
  change (AutoRank.check weights522 row && rows522.all (AutoRank.check weights522)) = true
  rw [P53Balance.verified522]
  decide +kernel

theorem wf523 : WellFounded (AutoRank.Edge rows523) := AutoRank.wellFounded checked523

theorem noCycle523 (i : Nat) : ¬Relation.TransGen (AutoRank.Edge rows523) i i :=
  AutoRank.noCycle checked523 i

theorem newEdge (t : Nat) : AutoRank.Edge rows523 (leaf (parameter t)) (index61 (parameter t)) :=
  ⟨row,by simp [rows523],t,(rowSpec t).2,(rowSpec t).1⟩

theorem disjointNumerical (t u : Nat) :
    origin t ≠ 13887735204779414439264255 + 50136571591057901133414531072*u ∧
    origin t ≠ 113149517491457922008547327 + 200546286364231604533658124288*u := by
  unfold origin
  omega

theorem parameterization (t : Nat) :
    origin t = base57 (7941389433340651665210 + 2^73*t) := by
  unfold origin base57
  omega

def Added135 (a : Nat) := ∃ t, a = index61 (parameter t)

theorem fresh (t : Nat) : Live (index61 (parameter t)) ∧ Added135 (index61 (parameter t)) ∧
    separated (index61 (parameter t)) := ⟨live61 _,⟨t,rfl⟩,gap61 _⟩

theorem injective (s t : Nat) (e : index61 (parameter s) = index61 (parameter t)) : s=t := by
  unfold index61 parameter at e
  omega

theorem kept (s : Nat) : ¬Added135 (leaf s) := by
  rintro ⟨t,h⟩
  exact distinct _ _ h.symm

def Reduced : Prop := ∀ i, Live i → ¬Added135 i → Transfer i

/-- The reverse implication only queries the smaller, retained leaf.
    No uncut exterior or induction on numerical convergence is used. -/
theorem reduced_iff : Remaining0 ↔ Reduced := by
  constructor
  · intro h i l _
    exact exterior h i l.1 l.2
  · intro h i p nf n443 n205 n343 n38 old
    by_cases added : Added135 i
    · obtain ⟨t,rfl⟩ := added
      exact transport (splice t) (h _ (liveLeaf _) (kept _))
    · apply h i _ added
      have noPrior (q : CollatzResidualBase0Rank0P53ThreeMod32.Prior i) : False := by
        apply old
        repeat' first | exact q | apply Or.inl
      have need : P53Weighted.Need i := ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,
        fun h => noPrior (Or.inr h)⟩,fun h => noPrior (Or.inl h)⟩
      exact ⟨(P53Local521.liveSpec i).mpr ⟨need,fun x=>old (Or.inl x)⟩,fun x=>old (Or.inr x)⟩

theorem local_equivalence : (∀ n : Nat,0<n → Converges n) ↔ Reduced :=
  convergence_iff_remaining.trans reduced_iff

/-- The two links constitute an actual affine route with one shared slope
    for the auxiliary. This is stronger than two pointwise meetings. -/
theorem route522 (t : Nat) :
    P53Balance.Route (index61 (parameter t)) [leaf (parameter t)] := by
  let s := parameter t
  have xod : oddCount (X (index61 s)) 27 = 1 := by
    rw [show X (index61 s)=579292536063871905056335695193627436602709+688955422485509273710666666413301224701952*s by unfold X index61; omega]
    exact (xLink s).2.1
  have bod : oddCount (Y (leaf s)) 106 = 61 := by
    rw [show Y (leaf s)=12763128328082875636607162634048404687832098111059169+79894107215382384841284699262266700246274042058768384*t by
        unfold s Y leaf parameter; omega]
    exact (yLink t).2.1
  have sod : oddCount (source s) 92 = 37 := by
    rw [show source s=220012476669187442712434615369804319122432066055917736558591+1377225077417221959466332908032194018796175918332535013113856*t by
        unfold s source parameter; omega]
    exact (sourceLink t).2.1
  have c : orbit (Y (index61 s)) 74 = orbit (source s) 33 := by
    rw [← right s, ← orbit_add]
    exact (fromAdaptive s).2.2
  have a1 := oddCount_add (origin s) 61 74
  have a2 := oddCount_add (source s) 33 59
  rw [right s, show oddCount (origin s) (61+74)=94 from (originBook s).2.1,
      show oddCount (origin s) 61=39 from (cut61Book s).2.1] at a1
  rw [show oddCount (source s) (33+59)=37 from sod,
      show oddCount (source s) 33=30 from (sourceBook s).2.1] at a2
  have ao : oddCount (Y (index61 s)) 133=62 := by
    rw [show (133:Nat)=74+59 by decide,oddCount_add,c]
    omega
  have yy : orbit (Y (leaf s)) 106 = orbit (Y (index61 s)) 133 := by
    rw [show (133:Nat)=74+59 by decide,orbit_add,c,←orbit_add]
    exact splice t
  change P53Balance.Route (index61 s) [leaf s]
  refine ⟨row.d,by decide +kernel, P53Balance.Chain.step (e:=row.s) (by decide +kernel)
    ⟨27,0,left s,?_⟩ (.finish ⟨106,133,yy,?_⟩)⟩
  · rw [xod,show oddCount (X (leaf s)) 0=0 from rfl]
    decide +kernel
  · rw [bod,ao]
    decide +kernel

end R107Adaptive
