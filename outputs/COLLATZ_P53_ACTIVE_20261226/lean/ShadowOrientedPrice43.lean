import ShadowOrientedLastRungForward
namespace ShadowOrientedPrice43
open ShadowOrientedMinimum ShadowOrientedHeightLadder CollatzCharacterBridge.CoberturaInverted
open TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

/-- Auxiliary natural-valued order, NOT the project Range523 or physical
minimum. Forward weight 4, reverse weight 3. -/
def score (a : Nat) (r : Bool) : Nat := if r then 3*X a else 4*Y a
def WMin (a : Nat) (r : Bool) : Prop :=
  Bad a r ∧ ∀ b s, Bad b s → score a r≤score b s

theorem hasMinimum (a : Nat) (r : Bool) (bad : Bad a r) : ∃ b s, WMin b s := by
  classical
  have H (n : Nat) : ∀ x q, score x q=n → Bad x q → ∃ b s, WMin b s := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x q eq hx
      by_cases lower : ∃ b s, Bad b s ∧ score b s<n
      · obtain ⟨b,s,hb,lt⟩ := lower
        exact ih (score b s) lt b s rfl hb
      · refine ⟨x,q,hx,?_⟩
        intro b s hb
        apply Classical.byContradiction
        intro ht
        exact lower ⟨b,s,hb,by omega⟩
  exact H (score a r) a r rfl bad

theorem payF {a r} (h : WMin a r) {j : Nat} (lt : 4*Y j<score a r) : Transfer j := by
  classical
  intro hx
  apply Classical.byContradiction
  intro bad
  have v := h.2 j false (show Bad j false from ⟨hx,bad⟩)
  change score a r≤4*Y j at v
  omega
theorem payR {a r} (h : WMin a r) {j : Nat} (lt : 3*X j<score a r) :
    Converges (Y j) → Converges (X j) := by
  classical
  intro hy
  apply Classical.byContradiction
  intro bad
  have v := h.2 j true (show Bad j true from ⟨hy,bad⟩)
  change score a r≤3*X j at v
  omega

theorem sourceF {a o q c : Nat} {r : Bool} (LM : WMin o r)
    (hq : 1≤q) (hc : 0<c) (eq : 3^q*c=4*a+3)
    (phase : (2^q*c)%3=2) (price : 3*(8*(2^q*c)-2)<score o r) :
    Converges (X a) → Converges (Y a) := by
  obtain ⟨j,XJ,_,A,B⟩ := ShadowOrientedTernaryExternalPrice.onePaySource hq hc eq phase
  intro good
  exact A.mp (payR LM (by rw [XJ]; exact price) (B.mpr good))

/-- The difficult last rung fits the 4:3 price exactly: 3*(8w-2)
is two units below 4*(6w-1). This does not certify reverse coverage. -/
theorem excludePhase3 {a n c : Nat} (hc : 0<c)
    (high : 3*X a+1=2^(n+11)*c)
    (phase : (3^(n+6)*c)%4=3) : ¬WMin a false := by
  intro LM
  obtain ⟨b,bl,low⟩ := lowerExists hc high
  have B := ShadowOriented17Reduce.reduction (a:=b) (n:=n) hc low
  have A := ShadowOriented17Reduce.reduction (a:=a) (n:=n+6) hc (by
    rw [show n+6+5=n+11 by omega]; exact high)
  let u := 3^(n+6)*c
  let W := 2^(n+5)*c
  have ul : u%4=3 := phase
  have W0 : W=9*b+7 := by unfold W; rw [←low]; unfold X; omega
  have WH : 2^(n+11)*c=64*W := by
    unfold W
    rw [show n+11=n+5+6 by omega,Nat.pow_add,show (2:Nat)^6=64 by decide]
    ac_rfl
  have Ya : Y a+1=192*W := by rw [WH] at high; unfold X at high; unfold Y; omega
  have u3 : u%3=0 := by
    unfold u
    rw [show n+6=(n+5)+1 by omega,Nat.pow_succ,show 3^(n+5)*3*c=3*(3^(n+5)*c) by ac_rfl]
    omega
  let m := 3*u/4
  have M : 3*u=4*m+1 := by unfold m; omega
  let j := (m-2)/3
  have J : m=3*j+2 := by unfold j; omega
  have U : u=4*j+3 := by omega
  let j1 := next j
  let j2 := next j1
  have Q1 : 3^(n+6)*c=4*j+3 := U
  have Q2 : 3^(n+8)*c=4*j1+3 := by
    rw [show n+8=n+6+2 by omega,Nat.pow_add,show (3:Nat)^2=9 by decide,
      show 3^(n+6)*9*c=9*u by unfold u; ac_rfl,U]
    unfold j1 next; omega
  have Q3 : 3^(n+10)*c=4*j2+3 := by
    rw [show n+10=n+8+2 by omega,Nat.pow_add,show (3:Nat)^2=9 by decide,
      show 3^(n+8)*9*c=9*(3^(n+8)*c) by ac_rfl,Q2]
    unfold j2 next; omega
  have P1 : 2^(n+6)*c=2*W := by
    unfold W
    rw [show n+6=n+5+1 by omega,Nat.pow_add,show (2:Nat)^1=2 by decide]
    ac_rfl
  have P2 : 2^(n+8)*c=8*W := by
    unfold W
    rw [show n+8=n+5+3 by omega,Nat.pow_add,show (2:Nat)^3=8 by decide]
    ac_rfl
  have P3 : 2^(n+10)*c=32*W := by
    unfold W
    rw [show n+10=n+5+5 by omega,Nat.pow_add,show (2:Nat)^5=32 by decide]
    ac_rfl
  have E3 : (2^(n+10)*c)%3=2 := by rw [P3]; omega
  have E1 : (2^(n+6)*c)%3=2 := by rw [P1]; omega
  have E2 : (2^(n+8)*c)%3=2 := by rw [P2]; omega
  have F1 : 3*(8*(2^(n+6)*c)-2)<score a false := by rw [P1]; unfold score; simp only [Bool.false_eq_true,if_false]; omega
  have F2 : 3*(8*(2^(n+8)*c)-2)<score a false := by rw [P2]; unfold score; simp only [Bool.false_eq_true,if_false]; omega
  have F3 : 3*(8*(2^(n+10)*c)-2)<score a false := by rw [P3]; unfold score; simp only [Bool.false_eq_true,if_false]; omega
  have CXa := converges_shift (X a) (n+6+5)
  rw [A.1] at CXa
  have CXb := converges_shift (X b) (n+5)
  rw [B.1] at CXb
  have Bgood : Converges (X b) := CXb.mp (CXa.mpr LM.1.1)
  have BY : 4*Y b<score a false := by unfold score Y; simp only [Bool.false_eq_true,if_false]; omega
  have YB := payF LM BY Bgood
  have CYb := converges_shift (Y b) (n+5)
  rw [B.2] at CYb
  have G0 : Converges (u-1) := CYb.mpr YB
  have L0 := samePair ul
  have PL : 3*u-1=4*X j := by unfold X; omega
  rw [PL] at L0
  have Jgood : Converges (X j) := (peel4 _).mp (L0.mp G0)
  have JY := sourceF LM (show 1≤n+6 by omega) hc Q1 E1 F1 Jgood
  have J1good : Converges (X j1) := by unfold j1; rw [nextX]; exact JY
  have J1Y := sourceF LM (show 1≤n+8 by omega) hc Q2 E2 F2 J1good
  have J2good : Converges (X j2) := by unfold j2; rw [nextX]; exact J1Y
  have Hpow : 3^(n+12)*c=729*u := by
    unfold u
    rw [show n+12=n+6+6 by omega,Nat.pow_add,show (3:Nat)^6=729 by decide]
    ac_rfl
  have PR : 3*(729*u)-1=4*Y j2 := by unfold j2 j1 next Y; omega
  have R0 := samePair (u:=729*u) (by omega)
  rw [PR] at R0
  have CY := converges_shift (Y a) (n+6+5)
  rw [A.2,show n+6+6=n+12 by omega,Hpow] at CY
  have good := sourceF LM (show 1≤n+10 by omega) hc Q3 E3 F3 J2good
  exact LM.1.2 (CY.mp (R0.mpr ((peel4 _).mpr good)))
theorem sufficient (exclude : ∀ a r, ¬WMin a r) :
    ∀ n : Nat, 0<n → Converges n := by
  apply CompressionDelta.convergence_iff_remaining.mpr
  intro i _ _ hx
  classical
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,s,h⟩ := hasMinimum i false (show Bad i false from ⟨hx,bad⟩)
  exact exclude b s h
end ShadowOrientedPrice43
