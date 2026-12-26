import ShadowBurdaDyadicGapMeetWitness
namespace ShadowBurdaDyadicGapMeetCatalogV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapDisjoint (Fresh)
open ShadowBurdaDyadicGapAsyncV2 (FreshOne)
open ShadowBurdaDyadicGapMeetNet (NoFive)
open ShadowBurdaDyadicGapRouterBank (Paid)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
structure RowCheck where
  k : Nat
  x : Prog
  y : Prog
structure MeetRow where
  w : Prog
  m : Nat
  checks : List RowCheck
def lower (r : MeetRow) : Prog := ⟨64*r.w.a+13,64*r.w.d⟩
def upper (r : MeetRow) : Prog := ⟨64*r.w.a+16,64*r.w.d⟩
def fresh4OK (r : MeetRow) : Bool := ShadowBurdaDyadicOddPort.rows.all
  (fun f => decide ((32*r.w.a+6)%f.root.d≠f.root.a%f.root.d ∧ f.root.d ∣ 32*r.w.d))
def fresh1OK (r : MeetRow) : Bool := ShadowBurdaAdjacentEvenV2.rows.all
  (fun f => decide ((8*r.w.a+1)%f.root.d≠f.root.a%f.root.d ∧ f.root.d ∣ 8*r.w.d))
def gapOK (x y : Prog) : Bool := decide (
  (y.a<x.a ∧ y.d≤x.d) ∨ (x.a+9<y.a ∧ x.d≤y.d) ∨
  (x.d=y.d ∧ y.a≠x.a+1 ∧ y.a≠x.a+3 ∧ y.a≠x.a+9))
def okStep (r : MeetRow) (k : Nat) (s : RowCheck) : Bool :=
  decide (s.k=k) && meet (lower r) k s.x 0 && meet (upper r) k s.y 0 && gapOK s.x s.y
def valid (r : MeetRow) : Bool :=
  fresh4OK r && fresh1OK r && meet (lower r) r.m (upper r) r.m &&
  (List.range r.m).all (fun k => decide (k=0 ∨ k%5≠0) || r.checks.any (okStep r k))
private theorem avoid (f : Prog) (A D z s : Nat)
    (fr : A%f.d≠f.a%f.d) (dv : f.d ∣ D) : A+D*z≠f.at s := by
  intro E
  have H := Nat.mod_eq_zero_of_dvd dv
  have L : (A+D*z)%f.d=A%f.d := by
    rw [Nat.add_mod,Nat.mul_mod,H]
    simp
  have R : (f.a+f.d*s)%f.d=f.a%f.d := by
    rw [Nat.add_mod,Nat.mul_mod]
    simp
  simp only [Prog.at] at E
  rw [E,R] at L
  exact fr L.symm
theorem fresh (r : MeetRow) (H : fresh4OK r=true) (v : Nat) : Fresh (64*r.w.at v+13) := by
  intro f fm s eq
  have P := of_decide_eq_true (List.all_eq_true.mp H f fm)
  apply avoid f.root (32*r.w.a+6) (32*r.w.d) v s P.1 P.2
  simp only [Prog.at] at eq ⊢
  rw [show 32*r.w.d*v=32*(r.w.d*v) by ac_rfl]
  omega
theorem freshOne (r : MeetRow) (H : fresh1OK r=true) (v : Nat) : FreshOne (8*r.w.at v+1) := by
  intro f fm s eq
  have P := of_decide_eq_true (List.all_eq_true.mp H f fm)
  apply avoid f.root (8*r.w.a+1) (8*r.w.d) v s P.1 P.2
  simp only [Prog.at] at eq ⊢
  rw [show 8*r.w.d*v=8*(r.w.d*v) by ac_rfl]
  omega
private theorem type (c p : Nat) (H : Paid c p) : c=1 ∨ c=3 ∨ c=9 := by
  cases H <;> decide
private theorem fourFactor (h b : Nat) (hn : h≠0) : (4^h*b)%4=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, h=k+1 := ⟨h-1,by omega⟩
  rw [Nat.pow_succ, show 4^k*4*b=4*(4^k*b) by ac_rfl]
  omega
theorem notPaid0 (v : Nat) (fr : Fresh (64*v+13)) (fo : FreshOne (8*v+1)) :
    ¬Paid 3 (64*v+13) := by
  intro H
  generalize E : 64*v+13=p at H
  cases H with
  | threeOdd t f fm s F =>
    exact fr f fm s (by rw [←F]; omega)
  | threeReturn h b f fm s F =>
    have H0 : h=0 := by
      by_cases hn : h=0
      · exact hn
      · have D := fourFactor h b hn
        omega
    subst h
    simp at E F
    exact fr f fm s (by omega)
  | threeQuarter h b f fm s F =>
    have H0 : h=0 := by
      by_cases hn : h=0
      · exact hn
      · have D := fourFactor h b hn
        omega
    subst h
    simp at E F
    exact fo f fm s (by omega)
  | threeEvenOdd t h c E' co ph => omega
  | threeEvenEven t h b E' f fm s F => omega
private theorem noGap (x y : Prog) (H : gapOK x y=true) (v c : Nat)
    (C : c=1 ∨ c=3 ∨ c=9) : y.at v≠x.at v+c := by
  intro E
  simp only [Prog.at] at E
  rcases of_decide_eq_true H with ⟨A,D⟩|⟨A,D⟩|⟨D,A,B,F⟩
  · have L := Nat.mul_le_mul_right v D
    omega
  · have L := Nat.mul_le_mul_right v D
    omega
  · rw [D] at E
    omega
private theorem lowerAt (r : MeetRow) (v : Nat) : (lower r).at v=64*r.w.at v+13 := by
  simp [lower,Prog.at,Nat.mul_add,Nat.mul_assoc]; omega
private theorem upperAt (r : MeetRow) (v : Nat) : (upper r).at v=64*r.w.at v+13+3 := by
  simp [upper,Prog.at,Nat.mul_add,Nat.mul_assoc]; omega
theorem sound (r : MeetRow) (H : valid r=true) (v : Nat) :
    Fresh (64*r.w.at v+13) ∧ NoFive (64*r.w.at v+13) ∧
    orbit (64*r.w.at v+13) r.m=orbit (64*r.w.at v+13+3) r.m := by
  simp only [valid,Bool.and_eq_true] at H
  obtain ⟨⟨⟨A,B⟩,M⟩,F⟩ := H
  have L := meet_sound (lower r) r.m (upper r) r.m M v
  rw [lowerAt,upperAt] at L
  refine ⟨fresh r A v,?_,L⟩
  intro k c q clk E E' P
  have C := type c q P
  by_cases Z : k=0
  · subst k
    change 64*r.w.at v+13=q at E
    change 64*r.w.at v+13+3=q+c at E'
    rw [show c=3 by omega,←E] at P
    exact notPaid0 (r.w.at v) (fresh r A v) (freshOne r B v) P
  · by_cases T : k<r.m
    · have R := List.all_eq_true.mp F k (List.mem_range.mpr T)
      simp only [Bool.or_eq_true] at R
      have K := R.resolve_left (by intro h; exact (of_decide_eq_true h).elim Z (fun h => h clk))
      obtain ⟨s,sm,Hs⟩ := List.any_eq_true.mp K
      simp only [okStep,Bool.and_eq_true] at Hs
      obtain ⟨⟨⟨_,U⟩,V⟩,W⟩ := Hs
      have LL := meet_sound (lower r) k s.x 0 U v
      have RR := meet_sound (upper r) k s.y 0 V v
      rw [lowerAt] at LL
      rw [upperAt] at RR
      change orbit (64*r.w.at v+13) k=s.x.at v at LL
      change orbit (64*r.w.at v+13+3) k=s.y.at v at RR
      rw [LL] at E
      rw [RR] at E'
      exact noGap s.x s.y W v c C (by omega)
    · rw [show k=r.m+(k-r.m) by omega,orbit_add,L] at E
      rw [show k=r.m+(k-r.m) by omega,orbit_add] at E'
      omega
end ShadowBurdaDyadicGapMeetCatalogV2
