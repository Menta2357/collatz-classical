import P53Calls345
import P53Limit37

namespace P53Local345
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53Phase1_27_31 (Prior)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- A live input on the integrated parent, before any use of this leaf. -/
def Live (i : Nat) := P53Weighted.Need i ∧ ¬(Prior i ∨ P53Local322.Target i)

private theorem active {i : Nat} (h : i%2048=33 ∨ i%2048=37)
    (safe : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe safe
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at h <;> omega
  have off : PhaseSeven.Off i := by unfold PhaseSeven.Off; omega
  have adm : P53Local322.Allowed i :=
    ⟨⟨⟨⟨hu,off,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,
       by unfold P53Local322.Target; omega⟩
  obtain ⟨hn,hp,nt⟩ := P53Local322.admissible adm
  exact ⟨hn,fun e => e.elim hp nt⟩

theorem fresh33 (t : Nat) : Live (33+55296*t) :=
  active (by omega) (P53Three.affineSafe _ _ _ (by unfold P53Three.AffineSafe; decide))

theorem fresh37 (t : Nat) : Live (37+6144*t) :=
  active (by omega) (P53Three.affineSafe _ _ _ (by unfold P53Three.AffineSafe; decide))

theorem seedForm (t : Nat) : seed t + 6107 = 2^92 * 3^35 * (t+1) := by
  change base + D*t + 6107 = D*(t+1)
  have e : base+6107=D := by decide +kernel
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem seedClass (t : Nat) : seed t % 6144 = 37 := by
  have h : D%6144=0 := by decide +kernel
  have k : base%6144=37 := by decide +kernel
  rw [seed,Nat.add_mod,Nat.mul_mod,h,k]
  simp

theorem seedLive (t : Nat) : Live (seed t) := by
  have h := seedClass t
  have e : seed t=37+6144*(seed t/6144) := by omega
  rw [e]
  exact fresh37 _

private theorem seedX (t : Nat) : X (seed t) = xa+xb*t := by
  unfold X seed xa xb
  rw [Nat.mul_assoc]
  omega

private theorem seedY (t : Nat) : Y (seed t) = ya+yb*t := by
  unfold Y seed ya yb
  rw [Nat.mul_assoc]
  omega

/-- Deliberately omit the entire history before the final splice.
    A witness for any chain with a smaller final source must pass this test. -/
def Hit (lim x y : Nat) : Prop :=
  ∃ p q, p ≤ lim ∧ q ≤ lim ∧ orbit x p = orbit y q

theorem noDirect (t : Nat) : ¬Hit 32 (X (seed t)) (Y (seed t)) := by
  rw [seedX,seedY]
  rintro ⟨p,q,hp,hq,e⟩
  exact apartXY t p q hp hq e

theorem noSmallerLast (t j : Nat) (lt : j<seed t) : ¬Hit 32 (Y j) (Y (seed t)) := by
  rw [seedY]
  rintro ⟨p,q,hp,hq,e⟩
  exact apartYY t j p q lt hp hq e

/-- A larger last source with the correct orientation and a strict rank debit. -/
theorem final37 (a : Nat) (h : a%6144=37) :
    a < 72*a+57 ∧ 4096 * rank (72*a+57) < 729 * rank a ∧
    Meet 13 (Y (72*a+57)) (Y a) := by
  have e : a=37+6144*(a/6144) := by omega
  have f : 72*a+57=2721+442368*(a/6144) := by omega
  refine ⟨by omega,?_,?_⟩
  · have g := edgeNew ⟨37,6144,2721,442368⟩ (List.mem_of_getElem? (i:=22) rfl) (a/6144)
    have down : 4096 * rank (2721+442368*(a/6144)) < 729 * rank (37+6144*(a/6144)) :=
      contraction g
    rw [←f,←e] at down
    exact down
  · have hit : Meet 13 (Y (2721+442368*(a/6144))) (Y (37+6144*(a/6144))) :=
      ⟨13,10,_,_,_,_,_,_,_,by decide,by decide,path1_14 _,path1_15 _⟩
    rw [←f,←e] at hit
    exact hit

/-- The competing clocks and candidate can be chosen after the positive
    parameter is fixed. The new route and the two impossibilities are
    unconditional. Only converting the route into Transfer requires support. -/
theorem comparison37 (u : Nat) (hu : 0<u) :
    let a := 2^92 * 3^35 * u - 6107
    Live a ∧ a%6144=37 ∧
    ¬ Hit 32 (X a) (Y a) ∧ (∀ j, j<a → ¬ Hit 32 (Y j) (Y a)) ∧
    Route a 13 (X a) 7 ∧
    (a < 72*a+57 ∧ 4096 * rank (72*a+57) < 729 * rank a ∧
      Meet 13 (Y (72*a+57)) (Y a)) ∧
    (IH a → Transfer a) ∧ (Exterior → Transfer a) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
  have eq : 2^92 * 3^35 * (t+1) - 6107 = seed t := by
    rw [←seedForm]
    omega
  dsimp only [Nat.succ_eq_add_one]

  rw [eq]
  have h := seedClass t
  refine ⟨seedLive t,h,noDirect t,noSmallerLast t,?_,final37 _ h,branch37 _ h,
    fun ext => fromPointwise ext _ (Or.inr h)⟩
  have e : seed t=37+6144*(seed t/6144) := by omega
  rw [e]
  exact route37 _

end P53Local345
