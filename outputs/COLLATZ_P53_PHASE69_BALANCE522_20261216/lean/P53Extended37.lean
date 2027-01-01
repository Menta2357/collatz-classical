import P53Compare37
import P53Full37

namespace P53Local345
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

/-- t is the original positive parameter minus one. All calculations
    take place over natural numbers, even at the first parameter. -/

def secondBase : Nat := D-22491
def secondSeed (t : Nat) : Nat := secondBase+D*t
def secondXa : Nat := 3*secondBase+2
def secondXb : Nat := 3*D
def secondYa : Nat := 27*secondBase+20
def secondYb : Nat := 27*D

def secondRootTest (n : Nat) : Bool :=
  screen secondYa secondYb 32 (orbit secondYa n) (slope secondYa secondYb n)

def secondApart (p q : Nat) : Bool :=
  (decide (orbit secondXa p < orbit secondYa q) && decide (slope secondXa secondXb p ≤ slope secondYa secondYb q)) ||
  (decide (orbit secondYa q < orbit secondXa p) && decide (slope secondYa secondYb q ≤ slope secondXa secondXb p))

theorem secondPrefixChecked :
    (List.range 33).all (fun n => legal secondXa secondXb n && legal secondYa secondYb n) = true := by
  decide +kernel

theorem secondSeparateChecked :
    (List.range 33).all (fun p => (List.range 33).all (secondApart p)) = true := by
  decide +kernel

private theorem secondRoot0 : secondRootTest 0 = true := by decide +kernel
private theorem secondRoot1 : secondRootTest 1 = true := by decide +kernel
private theorem secondRoot2 : secondRootTest 2 = true := by decide +kernel
private theorem secondRoot3 : secondRootTest 3 = true := by decide +kernel
private theorem secondRoot4 : secondRootTest 4 = true := by decide +kernel
private theorem secondRoot5 : secondRootTest 5 = true := by decide +kernel
private theorem secondRoot6 : secondRootTest 6 = true := by decide +kernel
private theorem secondRoot7 : secondRootTest 7 = true := by decide +kernel
private theorem secondRoot8 : secondRootTest 8 = true := by decide +kernel
private theorem secondRoot9 : secondRootTest 9 = true := by decide +kernel
private theorem secondRoot10 : secondRootTest 10 = true := by decide +kernel
private theorem secondRoot11 : secondRootTest 11 = true := by decide +kernel
private theorem secondRoot12 : secondRootTest 12 = true := by decide +kernel
private theorem secondRoot13 : secondRootTest 13 = true := by decide +kernel
private theorem secondRoot14 : secondRootTest 14 = true := by decide +kernel
private theorem secondRoot15 : secondRootTest 15 = true := by decide +kernel
private theorem secondRoot16 : secondRootTest 16 = true := by decide +kernel
private theorem secondRoot17 : secondRootTest 17 = true := by decide +kernel
private theorem secondRoot18 : secondRootTest 18 = true := by decide +kernel
private theorem secondRoot19 : secondRootTest 19 = true := by decide +kernel
private theorem secondRoot20 : secondRootTest 20 = true := by decide +kernel
private theorem secondRoot21 : secondRootTest 21 = true := by decide +kernel
private theorem secondRoot22 : secondRootTest 22 = true := by decide +kernel
private theorem secondRoot23 : secondRootTest 23 = true := by decide +kernel
private theorem secondRoot24 : secondRootTest 24 = true := by decide +kernel
private theorem secondRoot25 : secondRootTest 25 = true := by decide +kernel
private theorem secondRoot26 : secondRootTest 26 = true := by decide +kernel
private theorem secondRoot27 : secondRootTest 27 = true := by decide +kernel
private theorem secondRoot28 : secondRootTest 28 = true := by decide +kernel
private theorem secondRoot29 : secondRootTest 29 = true := by decide +kernel
private theorem secondRoot30 : secondRootTest 30 = true := by decide +kernel
private theorem secondRoot31 : secondRootTest 31 = true := by decide +kernel
private theorem secondRoot32 : secondRootTest 32 = true := by decide +kernel

theorem secondRootsChecked : (List.range 33).all secondRootTest = true := by
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32] : List Nat).all secondRootTest = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,
    secondRoot0, secondRoot1, secondRoot2, secondRoot3, secondRoot4, secondRoot5, secondRoot6, secondRoot7, secondRoot8, secondRoot9, secondRoot10, secondRoot11, secondRoot12, secondRoot13, secondRoot14, secondRoot15, secondRoot16, secondRoot17, secondRoot18, secondRoot19, secondRoot20, secondRoot21, secondRoot22, secondRoot23, secondRoot24, secondRoot25, secondRoot26, secondRoot27, secondRoot28, secondRoot29, secondRoot30, secondRoot31, secondRoot32]

theorem secondPrefixOK {n : Nat} (h : n≤32) :
    legal secondXa secondXb n = true ∧ legal secondYa secondYb n = true :=
  by
    have hh := List.all_eq_true.mp secondPrefixChecked n (List.mem_range.mpr (by omega))
    simpa only [Bool.and_eq_true] using hh

/-- The clocks p,q are independent, and t is unrestricted. -/
theorem secondApartXY (t p q : Nat) (hp : p≤32) (hq : q≤32) :
    orbit (secondXa+secondXb*t) p ≠ orbit (secondYa+secondYb*t) q := by
  have row := List.all_eq_true.mp secondSeparateChecked p (List.mem_range.mpr (by omega))
  have ok := List.all_eq_true.mp row q (List.mem_range.mpr (by omega))
  simp only [secondApart,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [forward (secondPrefixOK hp).1,forward (secondPrefixOK hq).2]
  rcases ok with h | h
  · exact Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2))
  · exact Ne.symm (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2)))

/-- The earlier part of any proposed chain has disappeared from the hypotheses.
    Even an ineligible smaller source cannot be its final source at this budget. -/
theorem secondApartYY (t j p q : Nat) (small : j < secondSeed t) (hp : p≤32) (hq : q≤32) :
    orbit (27*j+20) p ≠ orbit (secondYa+secondYb*t) q := by
  have lt : 27*j+20 < secondYa+secondYb*t := by
    unfold secondSeed at small
    unfold secondYa secondYb
    rw [Nat.mul_assoc]
    omega
  have root := List.all_eq_true.mp secondRootsChecked q (List.mem_range.mpr (by omega))
  rw [forward (secondPrefixOK hq).2]
  exact screenSound (by omega) lt root p hp

private theorem activeSecond {i : Nat} (h : i%2048=33 ∨ i%2048=37)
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

theorem secondSeedForm (t : Nat) : secondSeed t + 22491 = 2^92 * 3^35 * (t+1) := by
  change secondBase + D*t + 22491 = D*(t+1)
  have e : secondBase+22491=D := by decide +kernel
  rw [Nat.mul_add,Nat.mul_one]
  omega


theorem secondSeedClass (t : Nat) : secondSeed t % 55296 = 32805 := by
  have h : D%55296=0 := by decide +kernel
  have k : secondBase%55296=32805 := by decide +kernel
  rw [secondSeed,Nat.add_mod,Nat.mul_mod,h,k]
  simp

theorem secondSeedLive (t : Nat) : Live (secondSeed t) := by
  have h := secondSeedClass t
  have e : secondSeed t=32805+55296*(secondSeed t/55296) := by omega
  rw [e]
  exact activeSecond (by omega)
    (P53Three.affineSafe _ _ _ (by unfold P53Three.AffineSafe; decide))

private theorem secondSeedX (t : Nat) : X (secondSeed t) = secondXa+secondXb*t := by
  unfold X secondSeed secondXa secondXb
  rw [Nat.mul_assoc]
  omega

private theorem secondSeedY (t : Nat) : Y (secondSeed t) = secondYa+secondYb*t := by
  unfold Y secondSeed secondYa secondYb
  rw [Nat.mul_assoc]
  omega

theorem secondNoDirect (t : Nat) : ¬Hit 32 (X (secondSeed t)) (Y (secondSeed t)) := by
  rw [secondSeedX,secondSeedY]
  rintro ⟨p,q,hp,hq,e⟩
  exact secondApartXY t p q hp hq e

theorem secondNoSmallerLast (t j : Nat) (lt : j<secondSeed t) : ¬Hit 32 (Y j) (Y (secondSeed t)) := by
  rw [secondSeedY]
  rintro ⟨p,q,hp,hq,e⟩
  exact secondApartYY t j p q lt hp hq e


theorem compareHoldout (u : Nat) (hu : 0<u) :
    let a := 2^92 * 3^35 * u - 22491
    Live a ∧ a%6144=2085 ∧
    ¬ Hit 32 (X a) (Y a) ∧ (∀ j, j<a → ¬ Hit 32 (Y j) (Y a)) ∧
    (IH a → Transfer a) ∧ (Holdout37.Exterior → Transfer a) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
  have eq : 2^92 * 3^35 * (t+1) - 22491 = secondSeed t := by
    rw [←secondSeedForm]
    omega
  dsimp only [Nat.succ_eq_add_one]
  rw [eq]
  have h := secondSeedClass t
  have hn := (secondSeedLive t).1
  refine ⟨secondSeedLive t,by omega,secondNoDirect t,secondNoSmallerLast t,?_,?_⟩
  · exact Holdout37.phase37 _ (by omega) hn
  · exact fun ext => Holdout37.fromExterior ext _ (Or.inr (by omega)) hn

def allRows := rows ++ Holdout37.rows

theorem size349 : allRows.length = 349 := by
  rw [allRows,List.length_append,size]
  decide +kernel

theorem contraction349 {i j : Nat} (e : AutoRank.Edge allRows j i) :
    4096 * rank j < 729 * rank i := AutoRank.contraction Holdout37.combinedChecked e

theorem noCycle349 (i : Nat) : ¬ Relation.TransGen (AutoRank.Edge allRows) i i :=
  AutoRank.noCycle Holdout37.combinedChecked i

/-- Single interface for both entire live sectors. No restoration of a parent. -/
theorem full33and37 (ext : Holdout37.Exterior) (a : Nat) (hn : P53Weighted.Need a)
    (target : a%2048=33 ∨ a%2048=37) : Transfer a :=
  Holdout37.fromExterior ext a target hn

end P53Local345
