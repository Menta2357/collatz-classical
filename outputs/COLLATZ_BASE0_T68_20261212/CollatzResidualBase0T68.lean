import CollatzResidualBase0T56
import ElevenBridges29

/-! Discharge the ineligible transfer at c by two transfers off the
    enlarged support. No assumption on convergence of smaller inputs. -/
namespace CollatzResidualBase0T68
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768 (u i j c K start between left right finish dyadic)
open Base0Variable620 (Path liftPath)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def t (q : Nat) := 68+81*q
def a (p : Nat) := 1730+2592*p
def b (p : Nat) := 432+648*p

def Guard (q : Nat) : Prop := t q%1024≠741
def Added (x : Nat) : Prop := ∃ q, x=u (t q) ∧ Guard q
def Removed (x : Nat) : Prop := CollatzResidualBase0T56.Removed x ∨ Added x
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem disjoint {x : Nat} (h : Added x) : ¬CollatzResidualBase0T56.Removed x := by
  obtain ⟨q,rfl,_⟩ := h
  rintro ((((((((⟨s,e,ne,_⟩ | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,ne,_⟩) | ⟨s,e,hp,_⟩) | ⟨s,e,_⟩) | ⟨s,e,_⟩) | ⟨s,e,_⟩)
  · unfold u t at e; omega
  · unfold u t CollatzResidualBase0Ternary81.t at e; omega
  · unfold u t CollatzResidualBase0T5.t at e; omega
  · unfold u t CollatzResidualBase0T8.t at e; omega
  · unfold u t CollatzResidualBase0T11.t at e; omega
  · unfold CollatzResidualBase0T14.Phase at hp
    unfold u t CollatzResidualBase0T14.t at e; omega
  · unfold u t CollatzResidualBase0T29.t at e; omega
  · unfold u t CollatzResidualBase0T50.t at e; omega
  · unfold u t CollatzResidualBase0T56.t at e; omega

theorem first : Added 52732 := ⟨0,rfl,by unfold Guard t; decide⟩

theorem support32 {x : Nat} (h : Removed x) : x%32=28 := by
  rcases h with old | ⟨q,rfl,_⟩
  · exact CollatzResidualBase0T56.support32 old
  · unfold u; omega

theorem support {x : Nat} (h : Removed x) : x%8=4 := by
  have := support32 h
  omega

theorem cut (p : Nat) :
    Path (X (a p)) 2 (X (b p)) 0 0 "EE" := by
  have hp : Path 5192 2 1298 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (a p) = 5192 + 2^2*(1944*p) by unfold X a; omega,
      show X (b p) = 1298 + 3^0*(1944*p) by unfold X b; omega]
  exact liftPath hp (1944*p)

theorem feedPath (p : Nat) :
    Path (9*a p+8) 2 (Y (b p)) 1 2 "EO" := by
  have hp : Path 15578 2 11684 1 2 "EO" := by unfold Path; decide +kernel
  rw [show 9*a p+8 = 15578 + 2^2*(5832*p) by unfold a; omega,
      show Y (b p) = 11684 + 3^1*(5832*p) by unfold Y b; omega]
  exact liftPath hp (5832*p)

def Pair (x v n ox bx oy byy : Nat) (wx wy : String) : Prop :=
  Path (X v) n (9*x+8) ox bx wx ∧ Path (Y v) n (Y x) oy byy wy

theorem liftPair (x d v z n ox bx oy byy : Nat) (wx wy : String)
    (dx : 3^ox * (3*z) = 9*d) (dy : 3^oy * (27*z) = 27*d)
    (base : Pair x v n ox bx oy byy wx wy) (h : Nat) :
    Pair (x+d*h) (v+2^n*z*h) n ox bx oy byy wx wy := by
  constructor
  · rw [show X (v+2^n*z*h) = X v + 2^n*(3*z*h) by
          unfold X; simp only [Nat.mul_add, Nat.mul_assoc]; rw [Nat.mul_left_comm 3 (2^n)]; omega,
        show 9*(x+d*h)+8 = 9*x+8 + 3^ox*(3*z*h) by
          rw [← Nat.mul_assoc (3^ox), dx, Nat.mul_add, Nat.mul_assoc 9 d]; omega]
    exact liftPath base.1 (3*z*h)
  · rw [show Y (v+2^n*z*h) = Y v + 2^n*(27*z*h) by
          unfold Y; simp only [Nat.mul_add, Nat.mul_assoc]; rw [Nat.mul_left_comm 27 (2^n)]; omega,
        show Y (x+d*h) = Y x + 3^oy*(27*z*h) by
          unfold Y; rw [← Nat.mul_assoc (3^oy), dy, Nat.mul_add, Nat.mul_assoc 27 d]; omega]
    exact liftPath base.2 (27*z*h)

theorem row29 (h : Nat) : Pair (29+81*h) (187+512*h) 9
    5 919 4 547 "OOEEOEEOO" "OEEOEEOEO" := by
  exact liftPair 29 81 187 1 9 5 919 4 547 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row677 (h : Nat) : Pair (677+2187*h) (31192618+100663296*h) 25
    7 60818560 6 48236494 "EEEEEEEOEEEOEEEEOOEEOEEOO" "EOEOEOEEEEEEEEEEEEEEEOOEO" := by
  exact liftPair 677 2187 31192618 3 25 7 60818560 6 48236494 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row1406 (h : Nat) : Pair (1406+2187*h) (64747050+100663296*h) 25
    7 60818560 6 48236494 "EEEEEEEOEEEOEEEEOOEEOEEOO" "EOEOEOEEEEEEEEEEEEEEEOOEO" := by
  exact liftPair 1406 2187 64747050 3 25 7 60818560 6 48236494 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row2135 (h : Nat) : Pair (2135+6561*h) (1023973+3145728*h) 20
    8 1902767 7 1509623 "OEOEEEOEEEEOOEEOEEOO" "OOEOOEEEEEEEEEEEOOEO" := by
  exact liftPair 2135 6561 1023973 3 20 8 1902767 7 1509623 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row6509 (h : Nat) : Pair (6509+6561*h) (3121125+3145728*h) 20
    8 1902767 7 1509623 "OEOEEEOEEEEOOEEOEEOO" "OOEOOEEEEEEEEEEEOOEO" := by
  exact liftPair 6509 6561 3121125 3 20 8 1902767 7 1509623 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row4322 (h : Nat) : Pair (4322+19683*h) (22637770282+103079215104*h) 35
    9 62283524224 8 49411606078 "EEEEEEEOEEEOEEEEEOEEEOEEEEOOEEOEEOO" "EOEOEOEEEEEEEEEEOEEOEEEEEEEEEEEOOEO" := by
  exact liftPair 4322 19683 22637770282 3 35 9 62283524224 8 49411606078 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row10883 (h : Nat) : Pair (10883+19683*h) (56997508650+103079215104*h) 35
    9 62283524224 8 49411606078 "EEEEEEEOEEEOEEEEEOEEEOEEEEOOEEOEEOO" "EOEOEOEEEEEEEEEEOEEOEEEEEEEEEEEOOEO" := by
  exact liftPair 10883 19683 56997508650 3 35 9 62283524224 8 49411606078 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row17444 (h : Nat) : Pair (17444+59049*h) (3717331+12582912*h) 22
    10 8352461 9 8240801 "OOEOOEOEEEOEEEEEOOEEOO" "OEEEEEEEOOEOOEOEEEOOEO" := by
  exact liftPair 17444 59049 3717331 3 22 10 8352461 9 8240801 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row56810 (h : Nat) : Pair (56810+59049*h) (12105939+12582912*h) 22
    10 8352461 9 8240801 "OOEOOEOEEEOEEEEEOOEEOO" "OEEEEEEEOOEOOEOEEEOOEO" := by
  exact liftPair 56810 59049 12105939 3 22 10 8352461 9 8240801 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row37127 (h : Nat) : Pair (37127+59049*h) (15823279+25165824*h) 23
    10 15228697 9 12092293 "OOOOEEEEEOEEEEOOEEOEEOO" "OEOOOEOOEEEEEEEEEEEOOEO" := by
  exact liftPair 37127 59049 15823279 3 23 10 15228697 9 12092293 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row191 (h : Nat) : Pair (191+729*h) (807+3072*h) 10
    6 2081 5 1661 "OOOEEOEEOO" "OEOEEEOOEO" := by
  exact liftPair 191 729 807 3 10 6 2081 5 1661 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

theorem row434 (h : Nat) : Pair (434+729*h) (1831+3072*h) 10
    6 2081 5 1661 "OOOEEOEEOO" "OEOEEEOOEO" := by
  exact liftPair 434 729 1831 3 10 6 2081 5 1661 _ _
    (by decide) (by decide) (by unfold Pair Path X Y; decide +kernel) h

def Shape (v : Nat) : Prop :=
  v%8=2 ∨ v%32=5 ∨ (v%4=3 ∧ v%32≠31)

theorem auxiliary (rem : Remaining0) {v : Nat} (shape : Shape v)
    (ter : ¬3 ∣ v+1) : Transfer v := by
  unfold Shape at shape
  apply rem
  · rcases shape with h|h|h
    · exact ⟨2,(v+2)/4,by decide,by omega,by omega⟩
    · exact ⟨0,v+2,by decide,by omega,by simp⟩
    · exact ⟨0,v+2,by decide,by omega,by simp⟩
  · refine ⟨ter,by omega,?_⟩
    rintro (⟨a,_,_,e,_,_⟩ | ⟨a,k,d,e,r,_⟩)
    · omega
    · rw [Nat.mul_assoc] at r
      omega
  · intro h; have := support32 h; omega

theorem applyPair (rem : Remaining0) {x v n ox bx oy byy : Nat} {wx wy : String}
    (pair : Pair x v n ox bx oy byy wx wy) (s : Shape v) (ter : ¬3 ∣ v+1)
    (feed : Converges (X x) → Converges (9*x+8)) : Transfer x := by
  intro hx
  have xv : Converges (X v) := (converges_shift _ n).mp (by rw [pair.1.1]; exact feed hx)
  have hy := (converges_shift _ n).mpr (auxiliary rem s ter xv)
  rwa [pair.2.1] at hy

theorem selector (rem : Remaining0) (x : Nat) (r : x%81=29)
    (feed : Converges (X x) → Converges (9*x+8)) : Transfer x := by
  rcases ElevenBridges29.coverage x r with hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg | hg
  · have eq : 29+81*(x/81) = x := by omega
    have row := row29 (x/81)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by have hn := (TernaryFamilies.rank9 (x/81)).1.mpr ((TernaryFamilies.rank9 (x/81)).2.1.mpr (by rw [eq]; exact hg)); exact fun dv => hn (Nat.dvd_iff_mod_eq_zero.mp dv)) feed
  · have eq : 677+2187*(x/2187) = x := by omega
    have row := row677 (x/2187)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 1406+2187*(x/2187) = x := by omega
    have row := row1406 (x/2187)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 2135+6561*(x/6561) = x := by omega
    have row := row2135 (x/6561)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 6509+6561*(x/6561) = x := by omega
    have row := row6509 (x/6561)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 4322+19683*(x/19683) = x := by omega
    have row := row4322 (x/19683)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 10883+19683*(x/19683) = x := by omega
    have row := row10883 (x/19683)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 17444+59049*(x/59049) = x := by omega
    have row := row17444 (x/59049)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 56810+59049*(x/59049) = x := by omega
    have row := row56810 (x/59049)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 37127+59049*(x/59049) = x := by omega
    have row := row37127 (x/59049)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 191+729*(x/729) = x := by omega
    have row := row191 (x/729)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed
  · have eq : 434+729*(x/729) = x := by omega
    have row := row434 (x/729)
    rw [eq] at row
    exact applyPair rem row (by unfold Shape; omega) (by omega) feed

private theorem multipleEight (rem : Remaining0) {x : Nat} (even : x%8=0)
    (ter : ¬3 ∣ x+1) : Transfer x := by
  refine rem x ⟨1,(x+2)/2,by decide,by omega,by omega⟩ ⟨ter,?_,?_⟩ ?_
  · rintro ⟨m,e⟩; omega
  · rintro (⟨a,k,d,e,r,_⟩ | ⟨a,_,_,e,_,_⟩)
    · rw [Nat.mul_assoc] at r
      omega
    · omega
  · intro h; have := support h; omega

theorem phase29 (rem : Remaining0) (x : Nat) (phase : x%32=2) (r : x%81=29) :
    Transfer x := by
  obtain ⟨p,rfl⟩ : ∃ p, x=a p := ⟨x/2592,by unfold a; omega⟩
  apply selector rem _ r
  intro hx
  have xb := (converges_shift _ 2).mpr hx
  rw [(cut p).1] at xb
  have pb : Transfer (b p) := multipleEight rem (by unfold b; omega) (by unfold b; omega)
  exact (converges_shift _ 2).mp (by rw [(feedPath p).1]; exact pb xb)

theorem indirect (rem : Remaining0) (q : Nat) : Transfer (c (t q)) := by
  apply phase29 rem <;> unfold c t <;> omega

private theorem firstTwo (rem : Remaining0) (s : Nat) (good : s%1024≠741) :
    Transfer (i s) ∧ Transfer (j s) := by
  constructor
  · refine rem _ ⟨2,(i s+2)/4,by decide,by unfold i; omega,by unfold i; omega⟩
      ⟨by unfold i; omega,by unfold i; omega,?_⟩ ?_
    · unfold i
      rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
    · intro h; have hh := support h; unfold i at hh; omega
  · refine rem _ ⟨0,j s+2,by decide,by unfold j; omega,by simp⟩
      ⟨by unfold j; omega,fun d => good ((dyadic s).mp d),?_⟩ ?_
    · unfold j
      rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
    · intro h; have hh := support h; unfold j at hh; omega

theorem transfer (rem : Remaining0) (q : Nat) (g : Guard q) : Transfer (u (t q)) := by
  obtain ⟨pi,pj⟩ := firstTwo rem (t q) g
  have pc := indirect rem q
  intro hx
  have xi : Converges (X (i (t q))) :=
    (converges_shift _ 2).mp (by rwa [(start (t q)).1])
  have xj := (converges_shift _ 7).mpr (pi xi)
  rw [(between (t q)).1] at xj
  have hk := (converges_shift _ 3).mpr (pj xj)
  rw [(left (t q)).1] at hk
  have xc : Converges (X (c (t q))) :=
    (converges_shift _ 22).mp (by rwa [(right (t q)).1])
  have hy := (converges_shift _ 14).mpr (pc xc)
  rwa [(finish (t q)).1] at hy

theorem first_transfer (rem : Remaining0) : Transfer 52732 :=
  transfer rem 0 (by unfold Guard t; decide)

theorem remaining_iff : CollatzResidualBase0T56.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old x low el free
    exact old x low el (fun h => free (Or.inl h))
  · intro rem x low el old
    by_cases h : Added x
    · obtain ⟨q,rfl,g⟩ := h
      exact transfer rem q g
    · exact rem x low el (fun r => r.elim old h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0T56.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0T68
