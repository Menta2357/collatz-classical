import R370ShortSeeds
import R370ShortFamilies

namespace R370ShortLift
open R370ShortSeeds (J M seeds)
open R370ShortExchange
open R370Direct64Classes (Exact)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

-- The two order-50 checks are controls, not additional arms of the cut.
theorem controls :
    6 ∈ seeds ∧ 1206 ∈ seeds ∧ J 6 % 2^50=233921098809221 ∧
    J 1206 % 2^50=946404633608069 := by decide +kernel

theorem firstLeft : Tower .left 1 (J 130054) :=
  ⟨101363381, by decide +kernel, by unfold Depth Exact; decide +kernel⟩

theorem firstRight : Tower .right 1 (J 116918) :=
  ⟨91137294, by decide +kernel, by unfold Depth Exact; decide +kernel⟩

private theorem lowSeed (a : Arm) (k : Nat) (hk : 1≤k) (bound : k≤17) :
    ∃ w ∈ seeds, Tower a k (J w) := by
  have small : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
  cases a <;> rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨130054,by decide +kernel,101363381,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨3865606,by decide +kernel,3009408533,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨419101702,by decide +kernel,326261585429,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨8740600838,by decide +kernel,6804365817365,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨266438638598,by decide +kernel,207416625903125,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨124511252577286,by decide +kernel,96929274288584213,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨1742992368663558,by decide +kernel,1356881260832536085,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨474620953242565638,by decide +kernel,369481983416282822165,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨12292066375462747142,by decide +kernel,9569103583948678542869,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨2318135075589156699142,by decide +kernel,1804617220761001502094869,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨38916475317828907105286,by decide +kernel,30295620936595183917512213,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨7670260711635175572438022,by decide +kernel,5971129428006019543054857749,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨447719259051360195165486086,by decide +kernel,348539605590108271697667733013,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨7565874484942296775835450374,by decide +kernel,5889867044168289757099757319701,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨1651550246655927301841872419846,by decide +kernel,1285695578075790031081269317514773,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨94190044063316673611101206412294,by decide +kernel,73324879697831654795738139019097621,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨6178912925158817800795276592217094,by decide +kernel,4810147945106436461238929571451942421,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨116918,by decide +kernel,91137294,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨2279606,by decide +kernel,1774742382,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨132303030,by decide +kernel,102995121006,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨8990673078,by decide +kernel,6999041561454,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨1709797722294,by decide +kernel,1331039958127470,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨112760472127670,by decide +kernel,87781549904417646,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨6234841215584438,by decide +kernel,4853686890309800814,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨533155997617932470,by decide +kernel,415050229292097262446,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨16385826685962078390,by decide +kernel,12756006034884335424366,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨1953293954425464998070,by decide +kernel,1520596424463608707208046,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨88136482266796490148022,by decide +kernel,68612314852073135040287598,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨7417249263680485861804214,by decide +kernel,5774165575106866826489025390,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨254038116465064837501864118,by decide +kernel,197763091775845491660392944494,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨29036144029850156228906502326,by decide +kernel,22604000126026753236981885621102,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨643054403515398772578872117430,by decide +kernel,500603723523379451803840396055406,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨141352271028848862338712927914166,by decide +kernel,110039637111097365600802642271064942,by decide +kernel,by unfold Depth Exact; decide +kernel⟩
  · exact ⟨2169593231394015904733438056515766,by decide +kernel,1688980658913965634415199786415346542,by decide +kernel,by unfold Depth Exact; decide +kernel⟩

def top : Arm → Nat
  | .left => 52909584651972266457569743555197958
  | .right => 80054046109416430332690882994817206

def offset : Arm → Nat
  | .left => 41188949087444521374722639772536190485
  | .right => 62320315896144107156888050121555759982

def start (a : Arm) := F ((target a).at (offset a)) / 2^105
def slope (a : Arm) := 55*stride a*3^134
def parameter (a : Arm) (v : Nat) := offset a + (2^105*3^134)*v

theorem topMem (a : Arm) : top a ∈ seeds := by cases a <;> decide +kernel

theorem highInput (a : Arm) (v : Nat) :
    J (top a) + M*v = (input a).at (parameter a v) := by
  have initial : J (top a)=entry a+2^50*offset a := by cases a <;> decide +kernel
  change _=entry a+2^50*(offset a+(2^105*3^134)*v)
  rw [initial,Nat.mul_add (2^50),←Nat.add_assoc,←Nat.mul_assoc (2^50)]
  rfl

theorem highValue (a : Arm) (v : Nat) :
    F ((target a).at (parameter a v)) = 2^105*(start a+slope a*v) := by
  have initial : F ((target a).at (offset a)) = 2^105*start a := by
    cases a <;> decide +kernel
  have pos : 0<base a := by cases a <;> decide
  calc
    _ = F ((target a).at (offset a)) + (55*stride a)*((2^105*3^134)*v) := by
      simp only [F,target,Prog.at,parameter,Nat.mul_add,←Nat.mul_assoc]
      omega
    _ = _ := by
      rw [initial,Nat.mul_add (2^105)]
      unfold slope
      ac_rfl

-- At each k ≥ 18 it is enough to lift one of the two order-155 residues.
theorem high (a : Arm) (k : Nat) (hk : 18≤k) :
    ∃ r, r<2^(6*k-105) ∧ ∀ u, Tower a k (J (top a) + M*(r+2^(6*k-105)*u)) := by
  let e := 6*k-1-105
  have odd : slope a%2=1 := by cases a <;> decide +kernel
  obtain ⟨r,lt,hit⟩ := R370Direct64Classes.oneClass (start a) (slope a) e odd
  rw [show e+1=6*k-105 by unfold e; omega] at lt hit
  refine ⟨r,lt,fun u => ?_⟩
  let v := r+2^(6*k-105)*u
  have pos : 0<base a := by cases a <;> decide
  refine ⟨parameter a v,highInput a v,by omega,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),?_⟩
  rw [highValue,show 6*k-1=105+e by unfold e; omega,R370Direct64Classes.shift]
  exact (hit v).mpr (by unfold v; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt])

theorem liftAll (a : Arm) (k : Nat) (hk : 1≤k) :
    ∃ w r d : Nat, w∈seeds ∧ 0<d ∧ ∀ u, Tower a k (J w + M*(r+d*u)) := by
  by_cases low : k≤17
  · obtain ⟨w,mem,hit⟩ := lowSeed a k hk low
    obtain ⟨R,_,iffR⟩ := oneCylinder a k hk
    have div : 2^(50+6*k) ∣ M :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 50+6*k≤155)) _
    obtain ⟨m,hm⟩ := div
    refine ⟨w,0,1,mem,by decide,fun u => (iffR _).mpr ?_⟩
    rw [hm,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact (iffR _).mp hit
  · obtain ⟨r,_,hit⟩ := high a k (by omega)
    exact ⟨top a,r,2^(6*k-105),topMem a,Nat.pow_pos (by decide),hit⟩

end R370ShortLift
