import O2Class86
import R370O2Short232

/-! Exact local gain in the complement of the 146-bit progression.
The only leaf is paid from the exterior with this new cut removed. -/
namespace R370O2Bits86
open TerrasClock (orbit orbit_add)
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge (LiveNow Rest)
open P53Balance (NewDown newRank)
open R370Y58Height (aPhase jPhase)
open R370O2Row232 (i leaf center)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Prior := R370O2Short232.Updated
def origin (r : Nat) := i (param r)
def source (r : Nat) := leaf (param r)
def Cut (j : Nat) : Prop := ∃ r : Nat, j=origin r
def Updated (j : Nat) : Prop := Prior j ∨ Cut j
def Remaining : Prop := Rest Updated

theorem row_mem (r : Nat) : Pruned370.Rem Selector370Data.root
    (232+243*R370O2Row232.v (param r)) :=
  R370O2Row232.row_mem (param r)

theorem progression (r : Nat) :
    R370O2Row232.v (param r)=23567269815567150036595429052264270887+2^126*r ∧
    origin r=154624857259936071390102610011905881295871+3^8*2^126*r ∧
    source r=6198969753583234309186999885881616874041+289207845356544*2^86*r := by
  unfold origin source
  rw [(R370O2Row232.forms (param r)).1,(R370O2Row232.forms (param r)).2.1]
  simp only [R370O2Row232.v,param,seed,Nat.reducePow]
  omega

theorem joins (r : Nat) :
    orbit (X (origin r)) 31=orbit (X (source r)) 1 ∧
    orbit (Y (origin r)) 40=orbit (Y (source r)) 10 :=
  R370O2Row232.joins (param r)

theorem fromLeaf (r : Nat) (pay : Transfer (source r)) : Transfer (origin r) :=
  R370O2Row232.fromLeaf (param r) pay

theorem margin (r : Nat) :
    4096*newRank (source r) + 5822037755881432359 + 8148669392423485440*param r ≤
      729*newRank (origin r) :=
  R370O2Row232.margin (param r)

theorem priced (r : Nat) : NewDown (origin r) (source r) :=
  R370O2Row232.price (param r)

-- Any earlier synchronisation persists. Use the same centre at 10 and 40.
theorem offReserve (r j k : Nat) (hk : 10≤k)
    (hx : orbit (X j) k=center (param r))
    (hy : orbit (Y j) k=3*center (param r)-4) :
    ¬ R370ReserveShiftedSeedActive.Cut j := by
  have E : k+145=155+(k-10) := by omega
  intro cut
  have meet := O2Reserve232.cut_meets j cut
  have eq : orbit (X j) (k+145)=orbit (Y j) (k+145) := by
    rw [E,orbit_add,orbit_add (Y j),meet]
  rw [orbit_add,orbit_add (Y j),hx,hy] at eq
  exact gap r eq

theorem reservePair (r : Nat) :
    ¬R370ReserveShiftedSeedActive.Cut (origin r) ∧
    ¬R370ReserveShiftedSeedActive.Cut (source r) := by
  obtain ⟨ox,oy⟩ := R370O2Row232.originCuts (param r)
  obtain ⟨dx,dy⟩ := R370O2Row232.leafCuts (param r)
  exact ⟨offReserve r _ 40 (by decide) ox oy,offReserve r _ 10 (by decide) dx dy⟩

theorem residues (r : Nat) :
    origin r%2048=1023 ∧ source r%2048=569 ∧
    origin r%54=27 ∧ source r%54=1 ∧
    origin r%3888=1647 ∧ source r%3888=1945 := by
  unfold origin source
  rw [(R370O2Row232.forms (param r)).1,(R370O2Row232.forms (param r)).2.1]
  simp only [param,seed,Nat.reducePow]
  omega

theorem disjoint (j : Nat) (hit : Cut j) : ¬R370O2Short232.Cut j := by
  obtain ⟨r,rfl⟩ := hit
  rintro ⟨s,eq⟩
  have e : param r = R370O2Row232.param s := by
    change i (param r)=i (R370O2Row232.param s) at eq
    rw [(R370O2Row232.forms (param r)).1,
        (R370O2Row232.forms (R370O2Row232.param s)).1] at eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<7213895789838336) (Nat.add_left_cancel eq)
  have old : R370O2Row232.param s%4=1 := by
    unfold R370O2Row232.param
    rw [Nat.add_mod,Nat.mul_mod,show (2:Nat)^146%4=0 by decide,Nat.zero_mul]
    decide
  rw [←e,mod4] at old
  contradiction

-- The old current lemma is private. Use the public historical eliminators
-- at the same two phases, keeping the reserve hypothesis local.
theorem outsideBase (j : Nat) (phase : j%2048=1023 ∨ j%2048=569)
    (trit : j%54=27 ∨ j%54=1)
    (exclusive : j%4=3 ∨ j%3=1)
    (odd : ¬R370OddTernaryInverseActive.Cut j)
    (res : ¬R370ReserveShiftedSeedActive.Cut j) : LiveNow j ∧ ¬R370Direct64SwapDelta.Updated j := by
  have mid := O2History232.middleNo j (by clear odd res phase; omega)
  have noA : j%2048≠1021 := by rcases phase with hp|hp <;> rw [hp] <;> decide
  have noJ : j%2048≠1925 := by rcases phase with hp|hp <;> rw [hp] <;> decide
  obtain ⟨live,old⟩ := O2History232.freshScale2 phase trit exclusive
  refine ⟨live,?_⟩
  rintro ((((((((o|o1)|o2)|o3)|⟨u,eu⟩)|⟨v,ev⟩)|⟨x,ex⟩)|cyl)|⟨k,hk,h⟩)
  · exact old o
  · exact odd o1
  · exact mid o2
  · exact res o3
  · change j=R370Y58Height.a.at (4*R370Y58AP62.r u) at eu
    apply noA
    rw [eu,aPhase]
  · change j=R370Y58Height.a.at (4*R370Y58ReverseM5.r v) at ev
    apply noA
    rw [ev,aPhase]
  · change j=R370Y58Height.j.at (4*R370Y58ReverseM5.r x) at ex
    apply noJ
    rw [ex,jPhase]
  · change j%2^64=12912848999676903301 at cyl
    have H := congrArg (fun n : Nat => n%2048) cyl
    change (j%2^64)%2048=12912848999676903301%2048 at H
    rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 2^64)] at H
    exact noJ H
  · have H := congrArg (fun n : Nat => n%2048) (R370Direct64Tower.onSwap hk h)
    change (j%2^64)%2048=3689476962822127493%2048 at H
    rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 2^64)] at H
    exact noJ H

theorem outsideParent (j : Nat) (phase : j%2048=1023 ∨ j%2048=569)
    (trit : j%54=27 ∨ j%54=1) (exclusive : j%4=3 ∨ j%3=1)
    (odd : ¬R370OddTernaryInverseActive.Cut j)
    (res : ¬R370ReserveShiftedSeedActive.Cut j)
    (off : ¬R370O2Short232.Cut j) : LiveNow j ∧ ¬Prior j := by
  obtain ⟨live,base⟩ := outsideBase j phase trit exclusive odd res
  refine ⟨live,?_⟩
  rintro ((old|tower)|hit)
  · exact base old
  · have H := R370O2Short232.towerPhase j tower
    rw [H] at phase
    exact (by decide : ¬(1925=1023 ∨ 1925=569)) phase
  · exact off hit

theorem originFresh (r : Nat) : LiveNow (origin r) ∧ ¬Prior (origin r) := by
  obtain ⟨ph,_,tr,_,modI,_⟩ := residues r
  exact outsideParent _ (.inl ph) (.inl tr) (.inl (by omega))
    (O2Odd232.noI _ modI) (reservePair r).1 (disjoint _ ⟨r,rfl⟩)

theorem sourceRetained (r : Nat) : LiveNow (source r) ∧ ¬Updated (source r) := by
  obtain ⟨_,ph,_,tr,_,_⟩ := residues r
  have h3 : source r%3=1 := by omega
  have odd : ¬R370OddTernaryInverseActive.Cut (source r) :=
    O2Odd232.noD (R370O2Bridge127.w (R370O2Row232.n (param r)))
      (by unfold R370O2Bridge127.w; omega)
  have prev : ¬R370O2Short232.Cut (source r) := by
    rintro ⟨s,e⟩
    rw [e,(R370O2Row232.residues s).1] at ph
    contradiction
  have newOff : ¬Cut (source r) := by
    rintro ⟨s,e⟩
    rw [e,(residues s).1] at ph
    contradiction
  obtain ⟨live,out⟩ := outsideParent _ (.inr ph) (.inr tr) (.inr h3) odd (reservePair r).2 prev
  exact ⟨live,fun h => h.elim out newOff⟩

theorem localPay (r : Nat)
    (lower : ∀ j, LiveNow j → ¬Updated j → NewDown (origin r) j → Transfer j) :
    Transfer (origin r) :=
  fromLeaf r (lower _ (sourceRetained r).1 (sourceRetained r).2 (priced r))

theorem transferFamily (rem : Remaining) (r : Nat) : Transfer (origin r) :=
  localPay r (fun j live out _ => rem j live out)

theorem preserve_all_cuts (j : Nat) (old : Prior j) : Updated j := .inl old

theorem restore (rem : Remaining) : R370O2Short232.Remaining := by
  intro j live out
  by_cases hit : Cut j
  · obtain ⟨r,rfl⟩ := hit
    exact transferFamily rem r
  · exact rem j live (fun h => h.elim out hit)

theorem remaining_iff : R370O2Short232.Remaining ↔ Remaining :=
  ⟨fun rem j live out => rem j live (fun h => out (.inl h)),restore⟩

theorem exact_delta (j : Nat) : (LiveNow j ∧ ¬Prior j ∧ Updated j) ↔ Cut j := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨r,rfl⟩
    exact ⟨(originFresh r).1,(originFresh r).2,.inr ⟨r,rfl⟩⟩

theorem delta_progression (j : Nat) : (LiveNow j ∧ ¬Prior j ∧ Updated j) ↔
    ∃ r : Nat, j=154624857259936071390102610011905881295871 + 3^8*2^126*r := by
  rw [exact_delta]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,h.trans (progression r).2.1⟩
  · rintro ⟨r,h⟩
    exact ⟨r,h.trans (progression r).2.1.symm⟩

theorem residual_iff (j : Nat) :
    (LiveNow j ∧ ¬Updated j) ↔ (LiveNow j ∧ ¬Prior j) ∧ ¬Cut j := by
  constructor
  · exact fun ⟨live,out⟩ => ⟨⟨live,fun p => out (.inl p)⟩,fun h => out (.inr h)⟩
  · exact fun ⟨⟨live,out⟩,off⟩ => ⟨live,fun h => h.elim out off⟩

theorem witness :
    LiveNow (origin 0) ∧ ¬Prior (origin 0) ∧ Updated (origin 0) :=
  (exact_delta _).mpr ⟨0,rfl⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370O2Short232.convergence_iff_remaining.trans remaining_iff

end R370O2Bits86
