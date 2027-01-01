import CollatzResidualBase0Rank0Q12H4H3_52
import Base0Outside15

namespace Base0Q12H3Edges
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Corte58Q12 (aQ)
open Base0Q12H3_52 (a t e f)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Only odd leaves away from the entire original Q12 progression. -/
def Leaves : Prop :=
  ∀ i : Nat, i%2=1 → ¬(3 ∣ i+1) → ¬(8192 ∣ i+1) →
    i%32≠15 → i%196608≠45 → (∀ z, i≠aQ z) → Transfer i

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem leaf (h : Leaves) {i : Nat} (o : i%2=1) (t3 : i%3≠2)
    (hi : i%128≠127) (f15 : i%32≠15) (c : i%128≠45) (q : i%128≠49) :
    Transfer i := by
  apply h i o
  · intro bad
    obtain ⟨m,hm⟩ := bad
    omega
  · intro bad
    obtain ⟨m,hm⟩ := bad
    omega
  · exact f15
  · omega
  · intro z
    unfold aQ
    omega

def base45 (j : Nat) := 45+196608*j
def src45_0 (j : Nat) := 51+221184*j
def src45_1 (j : Nat) := 21+93312*j

theorem path45_0_left (j : Nat) :
    Path (X (base45 j)) 3 (155+663552*j) 2 7 "OEO" := by
  have p : Path 137 3 155 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (base45 j)=137+589824*j by unfold X base45; omega]
  exact liftAffine (z:=73728) p (by decide) (by decide) j

theorem path45_0_right (j : Nat) :
    Path (X (src45_0 j)) 0 (155+663552*j) 0 0 "" := by
  have p : Path 155 0 155 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (src45_0 j)=155+663552*j by unfold X src45_0; omega]
  exact liftAffine (z:=663552) p (by decide) (by decide) j

theorem path45_1_left (j : Nat) :
    Path (Y (src45_0 j)) 9 (74+314928*j) 3 169 "OEEEEOOEE" := by
  have p : Path 1397 9 74 3 169 "OEEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (src45_0 j)=1397+5971968*j by unfold Y src45_0; omega]
  exact liftAffine (z:=11664) p (by decide) (by decide) j

theorem path45_1_right (j : Nat) :
    Path (X (src45_1 j)) 3 (74+314928*j) 2 7 "OEO" := by
  have p : Path 65 3 74 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (src45_1 j)=65+279936*j by unfold X src45_1; omega]
  exact liftAffine (z:=34992) p (by decide) (by decide) j

theorem path45_2_left (j : Nat) :
    Path (Y (src45_1 j)) 0 (587+2519424*j) 0 0 "" := by
  have p : Path 587 0 587 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (src45_1 j)=587+2519424*j by unfold Y src45_1; omega]
  exact liftAffine (z:=2519424) p (by decide) (by decide) j

theorem path45_2_right (j : Nat) :
    Path (Y (base45 j)) 9 (587+2519424*j) 5 439 "OOEEOOOEE" := by
  have p : Path 1235 9 587 5 439 "OOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (base45 j)=1235+5308416*j by unfold Y base45; omega]
  exact liftAffine (z:=10368) p (by decide) (by decide) j

theorem edge45 (h : Leaves) (j : Nat) : Transfer (base45 j) := by
  have psrc45_0 : Transfer (src45_0 j) := by
    apply leaf h <;> unfold src45_0 <;> omega
  have psrc45_1 : Transfer (src45_1 j) := by
    apply leaf h <;> unfold src45_1 <;> omega
  intro hx
  have hx0 := (meeting (path45_0_left j) (path45_0_right j)).mp hx
  have hy0 := psrc45_0 hx0
  have hx1 := (meeting (path45_1_left j) (path45_1_right j)).mp hy0
  have hy1 := psrc45_1 hx1
  exact (meeting (path45_2_left j) (path45_2_right j)).mp hy1

def base127 (j : Nat) := 16383+24576*j
def src127_0 (j : Nat) := 4194277+6291456*j
def src127_1 (j : Nat) := 9437121+14155776*j
def src127_2 (j : Nat) := 497659+746496*j
def src127_3 (j : Nat) := 2097123+3145728*j

theorem path127_0_left (j : Nat) :
    Path (X (base127 j)) 3 (165887+248832*j) 3 19 "OOO" := by
  have p : Path 49151 3 165887 3 19 "OOO" := by
    unfold Path
    decide +kernel
  rw [show X (base127 j)=49151+73728*j by unfold X base127; omega]
  exact liftAffine (z:=9216) p (by decide) (by decide) j

theorem path127_0_right (j : Nat) :
    Path (X (src127_0 j)) 11 (165887+248832*j) 3 85 "OEOEEEOEEEE" := by
  have p : Path 12582833 11 165887 3 85 "OEOEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (src127_0 j)=12582833+18874368*j by unfold X src127_0; omega]
  exact liftAffine (z:=9216) p (by decide) (by decide) j

theorem path127_1_left (j : Nat) :
    Path (Y (src127_0 j)) 11 (4478948+6718464*j) 4 85 "OOEOOEEEEEE" := by
  have p : Path 113245499 11 4478948 4 85 "OOEOOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (src127_0 j)=113245499+169869312*j by unfold Y src127_0; omega]
  exact liftAffine (z:=82944) p (by decide) (by decide) j

theorem path127_1_right (j : Nat) :
    Path (X (src127_1 j)) 9 (4478948+6718464*j) 4 811 "OEEEOEEOO" := by
  have p : Path 28311365 9 4478948 4 811 "OEEEOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (src127_1 j)=28311365+42467328*j by unfold X src127_1; omega]
  exact liftAffine (z:=82944) p (by decide) (by decide) j

theorem path127_2_left (j : Nat) :
    Path (Y (src127_1 j)) 19 (1062875+1594323*j) 7 6331 "OOOOEOOEEEEEOEEEEEE" := by
  have p : Path 254802287 19 1062875 7 6331 "OOOOEOOEEEEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (src127_1 j)=254802287+382205952*j by unfold Y src127_1; omega]
  exact liftAffine (z:=729) p (by decide) (by decide) j

theorem path127_2_right (j : Nat) :
    Path (X (src127_2 j)) 10 (1062875+1594323*j) 6 2309 "OOEEOEOOEO" := by
  have p : Path 1492979 10 1062875 6 2309 "OOEEOEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (src127_2 j)=1492979+2239488*j by unfold X src127_2; omega]
  exact liftAffine (z:=2187) p (by decide) (by decide) j

theorem path127_3_left (j : Nat) :
    Path (Y (src127_2 j)) 10 (118097+177147*j) 2 11 "OEEOEEEEEE" := by
  have p : Path 13436813 10 118097 2 11 "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (src127_2 j)=13436813+20155392*j by unfold Y src127_2; omega]
  exact liftAffine (z:=19683) p (by decide) (by decide) j

theorem path127_3_right (j : Nat) :
    Path (X (src127_3 j)) 20 (118097+177147*j) 9 624479 "OOEOEOEOOEOEEEOEEEEO" := by
  have p : Path 6291371 20 118097 9 624479 "OOEOEOEOOEOEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (src127_3 j)=6291371+9437184*j by unfold X src127_3; omega]
  exact liftAffine (z:=9) p (by decide) (by decide) j

theorem path127_4_left (j : Nat) :
    Path (Y (src127_3 j)) 11 (746486+1119744*j) 3 121 "OEEEOEOEEEE" := by
  have p : Path 56622341 11 746486 3 121 "OEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (src127_3 j)=56622341+84934656*j by unfold Y src127_3; omega]
  exact liftAffine (z:=41472) p (by decide) (by decide) j

theorem path127_4_right (j : Nat) :
    Path (Y (base127 j)) 4 (746486+1119744*j) 3 29 "OEOO" := by
  have p : Path 442361 4 746486 3 29 "OEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (base127 j)=442361+663552*j by unfold Y base127; omega]
  exact liftAffine (z:=41472) p (by decide) (by decide) j

theorem edge127 (h : Leaves) (j : Nat) : Transfer (base127 j) := by
  have psrc127_0 : Transfer (src127_0 j) := by
    apply leaf h <;> unfold src127_0 <;> omega
  have psrc127_1 : Transfer (src127_1 j) := by
    apply leaf h <;> unfold src127_1 <;> omega
  have psrc127_2 : Transfer (src127_2 j) := by
    apply leaf h <;> unfold src127_2 <;> omega
  have psrc127_3 : Transfer (src127_3 j) := by
    apply leaf h <;> unfold src127_3 <;> omega
  intro hx
  have hx0 := (meeting (path127_0_left j) (path127_0_right j)).mp hx
  have hy0 := psrc127_0 hx0
  have hx1 := (meeting (path127_1_left j) (path127_1_right j)).mp hy0
  have hy1 := psrc127_1 hx1
  have hx2 := (meeting (path127_2_left j) (path127_2_right j)).mp hy1
  have hy2 := psrc127_2 hx2
  have hx3 := (meeting (path127_3_left j) (path127_3_right j)).mp hy2
  have hy3 := psrc127_3 hx3
  exact (meeting (path127_4_left j) (path127_4_right j)).mp hy3

/-- Every terminal in this orientation misses Q12, even when i > a j. -/
theorem terminal {j h u i : Nat} (entry : t j+1=2^(h+3)*u)
    (phase : 3^(h+1)*u=4*i+3) :
    i%3=0 ∧ (i%9=0 ∨ i%9=6) ∧ (∀ z, i≠aQ z) := by
  have congr : i%27=18 ∨ i%9=6 := by
    cases h with
    | zero =>
      left
      change 3*u=4*i+3 at phase
      change t j+1=8*u at entry
      have ht : (8*u)%9=2 := by rw [←entry]; unfold t; omega
      have hu : u%9=7 := by omega
      omega
    | succ k =>
      right
      have hp : 3^(k+1+1)*u=9*(3^k*u) := by
        rw [Nat.pow_succ, Nat.pow_succ]
        change _ = (3*3)*(3^k*u)
        ac_rfl
      rw [hp] at phase
      omega
  refine ⟨by omega,by omega,?_⟩
  intro z
  unfold aQ
  omega

theorem payNon15 (leaves : Leaves) {i : Nat} (odd : i%2=1)
    (three : i%3=0) (outQ : ∀ z, i≠aQ z) (out15 : i%32≠15) : Transfer i := by
  by_cases h45 : i%196608=45
  · rw [show i=base45 (i/196608) by unfold base45; omega]
    exact edge45 leaves _
  by_cases hi : 8192 ∣ i+1
  · obtain ⟨m,hm⟩ := hi
    have mod3 : m%3=2 := by omega
    rw [show i=base127 (m/3) by unfold base127; omega]
    exact edge127 leaves _
  apply leaves i odd _ hi out15 h45 outQ
  rintro ⟨m,hm⟩
  omega

theorem payEdges (leaves : Leaves) {i : Nat}
    (three : i%3=0) (edge : i%128=45 ∨ i%128=127) : Transfer i := by
  apply payNon15 leaves (by omega) three _ (by omega)
  intro z
  unfold aQ
  omega

/-- Only the requested inputs, not the historical universal premise. -/
def EvenInputs : Prop :=
  (∀ i : Nat, i%2=0 → (i%9=0 ∨ i%9=6) → Transfer i) ∧
  (∀ n : Nat, Transfer (94+576*n)) ∧ (∀ n : Nat, Transfer (4546+27648*n))

theorem pay15 (payU : ∀ n : Nat, Transfer (94+576*n))
    (payV : ∀ n : Nat, Transfer (4546+27648*n))
    {i : Nat} (three : i%3=0) (ph : i%32=15) : Transfer i := by
  let n := i/96
  have eq : i=Base0Outside15.a (3*n) := by
    unfold Base0Outside15.a
    dsimp [n]
    omega
  have hu : Transfer (Base0Outside15.u (3*n)) := by
    rw [show Base0Outside15.u (3*n)=94+576*n by
      unfold Base0Outside15.u Base0Outside15.a; omega]
    exact payU n
  have hv : Transfer (Base0Outside15.v (3*n)) := by
    rw [show Base0Outside15.v (3*n)=4546+27648*n by
      unfold Base0Outside15.v Base0Outside15.a; omega]
    exact payV n
  rw [eq]
  intro hx
  have xu := (meeting (Base0Outside15.originalX (3*n))
    (Base0Outside15.sourceUX (3*n))).mp hx
  have xv := (meeting (Base0Outside15.sourceUY (3*n))
    (Base0Outside15.sourceVX (3*n))).mp (hu xu)
  exact (meeting (Base0Outside15.sourceVY (3*n))
    (Base0Outside15.originalY (3*n))).mp (hv xv)

/-- Pay the two earlier nodes without calling the former residual. -/
theorem transport (leaves : Leaves) {j h u i : Nat}
    (entry : t j+1=2^(h+3)*u) (odd : u%2=1)
    (phase : 3^(h+1)*u=4*i+3) (pi : Transfer i) : Transfer (a j) := by
  have pe : Transfer (e j) := by apply leaf leaves <;> unfold e <;> omega
  have pf : Transfer (f j) := by apply leaf leaves <;> unfold f <;> omega
  intro hx
  have he := (meeting (Base0Q12H3_52.ax1 j) (Base0Q12H3_52.ex j)).mp hx
  have hf := (meeting (Base0Q12H3_52.ey j) (Base0Q12H3_52.fx j)).mp (pe he)
  exact Base0Q12H3_52.transportPhysical j h u i entry odd phase pi (pf hf)

theorem closeEdges (leaves : Leaves) {j h u i : Nat}
    (entry : t j+1=2^(h+3)*u) (odd : u%2=1)
    (phase : 3^(h+1)*u=4*i+3) (edge : i%128=45 ∨ i%128=127) :
    Transfer (a j) :=
  transport leaves entry odd phase (payEdges leaves (terminal entry phase).1 edge)

theorem fullPhase (leaves : Leaves) (ev : EvenInputs) {j h u i : Nat}
    (entry : t j+1=2^(h+3)*u) (odd : u%2=1)
    (phase : 3^(h+1)*u=4*i+3) : Transfer (a j) := by
  obtain ⟨three,allowed,noQ⟩ := terminal entry phase
  apply transport leaves entry odd phase
  by_cases par : i%2=0
  · exact ev.1 i par allowed
  by_cases p : i%32=15
  · exact pay15 ev.2.1 ev.2.2 three p
  exact payNon15 leaves (by omega) three noQ p

end Base0Q12H3Edges
