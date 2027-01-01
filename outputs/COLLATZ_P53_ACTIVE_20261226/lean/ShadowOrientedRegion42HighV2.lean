import ShadowOrientedNegativeTail2RRegion7Coprime
namespace ShadowOrientedRegion42HighV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedExternalChecker (pathOK)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure CutRow where
  w : Prog
  cut : Nat
  u : Nat
  v : Nat
  terminal : Prog
  P : List Edge
  Q : List Edge

def affineMinus (m : Nat) (w : Prog) : Prog := ⟨m*w.a-1,m*w.d⟩
def root (s : CutRow) : Prog := affineMinus 32 s.w
def source (s : CutRow) : Prog := affineMinus s.u s.w
def target (s : CutRow) : Prog := affineMinus s.v s.w
def budget (s : CutRow) : Prog := ⟨336*s.w.a,336*s.w.d⟩

def valid (s : CutRow) : Bool :=
  decide (0<s.w.a ∧ s.w.a≤s.w.d ∧ s.w.d∣192 ∧ 2≤s.u ∧ s.u<32 ∧ 0<s.v) &&
  meet (root s) s.cut (target s) 0 &&
  pathOK (budget s) false (source s) s.terminal s.P &&
  pathOK (budget s) true (target s) s.terminal s.Q

theorem affineAt (m : Nat) (w : Prog) (p : 0<m*w.a) (t : Nat) :
    (affineMinus m w).at t=m*w.at t-1 := by
  change m*w.a-1+(m*w.d)*t=m*(w.a+w.d*t)-1
  rw [Nat.mul_add,Nat.mul_assoc]; omega

theorem liftRow (s : CutRow) (ok : valid s=true) (t : Nat)
    {o : Nat} {rev : Bool} (LM : WMin o rev)
    (B : 42*(32*s.w.at t)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (earlier : ∀ m<32*s.w.at t-1, 0<m → Converges m) :
    Converges (32*s.w.at t-1) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have H := ok.1.1.1
  rcases H with ⟨wp,wd,div,u0,u1,v0⟩
  have P : 0<s.w.at t := by unfold Prog.at; omega
  have D0 : 0<s.u*s.w.at t := Nat.mul_pos (by omega) P
  have D1 : s.u*s.w.at t<32*s.w.at t := Nat.mul_lt_mul_of_pos_right u1 P
  have D2 : 2*s.w.at t≤s.u*s.w.at t := Nat.mul_le_mul_right _ u0
  have C:=earlier (s.u*s.w.at t-1) (by omega) (by omega)
  have EU:=affineAt s.u s.w (Nat.mul_pos (by omega) wp) t
  have EV:=affineAt s.v s.w (Nat.mul_pos v0 wp) t
  have EN:=affineAt 32 s.w (Nat.mul_pos (by decide) wp) t
  have E := meet_sound (root s) s.cut (target s) 0 ok.1.1.2 t
  change orbit ((root s).at t) s.cut=(target s).at t at E
  have P0 : 4*(budget s).at t=42*(32*s.w.at t) := by
    change 4*(336*s.w.a+(336*s.w.d)*t)=42*(32*(s.w.a+s.w.d*t))
    simp only [Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
  have B0 : 4*(budget s).at t≤ShadowOrientedPrice43NarrowDual.score o rev := by rw [P0]; exact B
  have L : State (source s) false t := by
    change Converges ((source s).at t)
    unfold source
    rwa [EU]
  have C1 := ShadowOrientedWeightedExternalPathV2.pathSound ok.1.2 t LM B0 L
  have CT : Converges ((target s).at t) := by
    apply Classical.byContradiction
    intro N
    exact ShadowOrientedWeightedExternalPathV2.pathSound ok.2 t LM B0 N C1
  have R := (converges_shift ((root s).at t) s.cut).mp (E.symm ▸ CT)
  unfold root at R
  rwa [EN] at R

def row0 : CutRow := ⟨⟨1,4⟩,3,27,108,⟨13,54⟩,[⟨.forward,⟨13,54⟩⟩],[⟨.forward,⟨161,648⟩⟩,
  ⟨.forward,⟨242,972⟩⟩,
  ⟨.forward,⟨121,486⟩⟩,
  ⟨.forward,⟨182,729⟩⟩,
  ⟨.drop ⟨6,27⟩,⟨20,81⟩⟩,
  ⟨.backward,⟨13,54⟩⟩]⟩
theorem ok0 : valid row0=true := by decide +kernel

def row1 : CutRow := ⟨⟨3,4⟩,3,27,108,⟨20,27⟩,[⟨.forward,⟨40,54⟩⟩,
  ⟨.forward,⟨20,27⟩⟩],[⟨.forward,⟨485,648⟩⟩,
  ⟨.forward,⟨728,972⟩⟩,
  ⟨.forward,⟨364,486⟩⟩,
  ⟨.forward,⟨182,243⟩⟩,
  ⟨.drop ⟨6,9⟩,⟨20,27⟩⟩]⟩
theorem ok1 : valid row1=true := by decide +kernel

def row2 : CutRow := ⟨⟨4,6⟩,1,24,48,⟨127,192⟩,[⟨.forward,⟨143,216⟩⟩,
  ⟨.backward,⟨286,432⟩⟩,
  ⟨.backward,⟨572,864⟩⟩,
  ⟨.backward,⟨1144,1728⟩⟩,
  ⟨.backward,⟨2288,3456⟩⟩,
  ⟨.drop ⟨84,128⟩,⟨254,384⟩⟩,
  ⟨.forward,⟨127,192⟩⟩],[⟨.backward,⟨127,192⟩⟩]⟩
theorem ok2 : valid row2=true := by decide +kernel

def row3 : CutRow := ⟨⟨2,24⟩,3,27,108,⟨20,243⟩,[⟨.forward,⟨80,972⟩⟩,
  ⟨.forward,⟨40,486⟩⟩,
  ⟨.forward,⟨20,243⟩⟩],[⟨.forward,⟨323,3888⟩⟩,
  ⟨.forward,⟨485,5832⟩⟩,
  ⟨.forward,⟨728,8748⟩⟩,
  ⟨.forward,⟨364,4374⟩⟩,
  ⟨.forward,⟨182,2187⟩⟩,
  ⟨.drop ⟨6,81⟩,⟨20,243⟩⟩]⟩
theorem ok3 : valid row3=true := by decide +kernel

def row4 : CutRow := ⟨⟨6,24⟩,3,27,108,⟨121,486⟩,[⟨.forward,⟨242,972⟩⟩,
  ⟨.forward,⟨121,486⟩⟩],[⟨.forward,⟨971,3888⟩⟩,
  ⟨.forward,⟨1457,5832⟩⟩,
  ⟨.forward,⟨2186,8748⟩⟩,
  ⟨.forward,⟨1093,4374⟩⟩,
  ⟨.forward,⟨1640,6561⟩⟩,
  ⟨.drop ⟨60,243⟩,⟨182,729⟩⟩,
  ⟨.backward,⟨121,486⟩⟩]⟩
theorem ok4 : valid row4=true := by decide +kernel

def row5 : CutRow := ⟨⟨14,24⟩,3,27,108,⟨283,486⟩,[⟨.forward,⟨566,972⟩⟩,
  ⟨.forward,⟨283,486⟩⟩],[⟨.forward,⟨2267,3888⟩⟩,
  ⟨.forward,⟨3401,5832⟩⟩,
  ⟨.forward,⟨5102,8748⟩⟩,
  ⟨.forward,⟨2551,4374⟩⟩,
  ⟨.forward,⟨3827,6561⟩⟩,
  ⟨.drop ⟨141,243⟩,⟨425,729⟩⟩,
  ⟨.backward,⟨283,486⟩⟩]⟩
theorem ok5 : valid row5=true := by decide +kernel

def row6 : CutRow := ⟨⟨18,24⟩,3,27,108,⟨182,243⟩,[⟨.forward,⟨728,972⟩⟩,
  ⟨.forward,⟨364,486⟩⟩,
  ⟨.forward,⟨182,243⟩⟩],[⟨.forward,⟨2915,3888⟩⟩,
  ⟨.forward,⟨4373,5832⟩⟩,
  ⟨.forward,⟨6560,8748⟩⟩,
  ⟨.forward,⟨3280,4374⟩⟩,
  ⟨.forward,⟨1640,2187⟩⟩,
  ⟨.drop ⟨60,81⟩,⟨182,243⟩⟩]⟩
theorem ok6 : valid row6=true := by decide +kernel

def row7 : CutRow := ⟨⟨12,48⟩,3,27,108,⟨182,729⟩,[⟨.forward,⟨485,1944⟩⟩,
  ⟨.forward,⟨728,2916⟩⟩,
  ⟨.forward,⟨364,1458⟩⟩,
  ⟨.forward,⟨182,729⟩⟩],[⟨.forward,⟨1943,7776⟩⟩,
  ⟨.forward,⟨2915,11664⟩⟩,
  ⟨.forward,⟨4373,17496⟩⟩,
  ⟨.forward,⟨6560,26244⟩⟩,
  ⟨.forward,⟨3280,13122⟩⟩,
  ⟨.forward,⟨1640,6561⟩⟩,
  ⟨.drop ⟨60,243⟩,⟨182,729⟩⟩]⟩
theorem ok7 : valid row7=true := by decide +kernel

def row8 : CutRow := ⟨⟨20,48⟩,1,24,48,⟨11507,27648⟩,[⟨.forward,⟨719,1728⟩⟩,
  ⟨.lift ⟨239,576⟩,⟨6473,15552⟩⟩,
  ⟨.backward,⟨12946,31104⟩⟩,
  ⟨.backward,⟨25892,62208⟩⟩,
  ⟨.backward,⟨17261,41472⟩⟩,
  ⟨.backward,⟨11507,27648⟩⟩],[⟨.backward,⟨1918,4608⟩⟩,
  ⟨.backward,⟨3836,9216⟩⟩,
  ⟨.backward,⟨2557,6144⟩⟩,
  ⟨.backward,⟨5114,12288⟩⟩,
  ⟨.lift ⟨1704,4096⟩,⟨46028,110592⟩⟩,
  ⟨.forward,⟨23014,55296⟩⟩,
  ⟨.forward,⟨11507,27648⟩⟩]⟩
theorem ok8 : valid row8=true := by decide +kernel

def row9 : CutRow := ⟨⟨32,48⟩,1,24,48,⟨18419,27648⟩,[⟨.forward,⟨1151,1728⟩⟩,
  ⟨.lift ⟨383,576⟩,⟨10361,15552⟩⟩,
  ⟨.backward,⟨20722,31104⟩⟩,
  ⟨.backward,⟨41444,62208⟩⟩,
  ⟨.backward,⟨27629,41472⟩⟩,
  ⟨.backward,⟨18419,27648⟩⟩],[⟨.backward,⟨3070,4608⟩⟩,
  ⟨.backward,⟨6140,9216⟩⟩,
  ⟨.backward,⟨4093,6144⟩⟩,
  ⟨.backward,⟨8186,12288⟩⟩,
  ⟨.lift ⟨2728,4096⟩,⟨73676,110592⟩⟩,
  ⟨.forward,⟨36838,55296⟩⟩,
  ⟨.forward,⟨18419,27648⟩⟩]⟩
theorem ok9 : valid row9=true := by decide +kernel

def row10 : CutRow := ⟨⟨36,48⟩,1,24,48,⟨863,1152⟩,[],[⟨.backward,⟨1151,1536⟩⟩,
  ⟨.lift ⟨383,512⟩,⟨10361,13824⟩⟩,
  ⟨.forward,⟨15542,20736⟩⟩,
  ⟨.forward,⟨7771,10368⟩⟩,
  ⟨.forward,⟨11657,15552⟩⟩,
  ⟨.drop ⟨431,576⟩,⟨1295,1728⟩⟩,
  ⟨.backward,⟨863,1152⟩⟩]⟩
theorem ok10 : valid row10=true := by decide +kernel

def row11 : CutRow := ⟨⟨44,48⟩,3,27,108,⟨668,729⟩,[⟨.forward,⟨1781,1944⟩⟩,
  ⟨.forward,⟨2672,2916⟩⟩,
  ⟨.forward,⟨1336,1458⟩⟩,
  ⟨.forward,⟨668,729⟩⟩],[⟨.forward,⟨7127,7776⟩⟩,
  ⟨.forward,⟨10691,11664⟩⟩,
  ⟨.forward,⟨16037,17496⟩⟩,
  ⟨.forward,⟨24056,26244⟩⟩,
  ⟨.forward,⟨12028,13122⟩⟩,
  ⟨.forward,⟨6014,6561⟩⟩,
  ⟨.drop ⟨222,243⟩,⟨668,729⟩⟩]⟩
theorem ok11 : valid row11=true := by decide +kernel

def row12 : CutRow := ⟨⟨48,48⟩,1,24,48,⟨1151,1152⟩,[],[⟨.backward,⟨1535,1536⟩⟩,
  ⟨.lift ⟨511,512⟩,⟨13817,13824⟩⟩,
  ⟨.forward,⟨20726,20736⟩⟩,
  ⟨.forward,⟨10363,10368⟩⟩,
  ⟨.forward,⟨15545,15552⟩⟩,
  ⟨.drop ⟨575,576⟩,⟨1727,1728⟩⟩,
  ⟨.backward,⟨1151,1152⟩⟩]⟩
theorem ok12 : valid row12=true := by decide +kernel

def row13 : CutRow := ⟨⟨8,96⟩,3,27,108,⟨3280,39366⟩,[⟨.forward,⟨323,3888⟩⟩,
  ⟨.forward,⟨485,5832⟩⟩,
  ⟨.forward,⟨728,8748⟩⟩,
  ⟨.forward,⟨364,4374⟩⟩,
  ⟨.forward,⟨182,2187⟩⟩,
  ⟨.lift ⟨60,729⟩,⟨1640,19683⟩⟩,
  ⟨.backward,⟨3280,39366⟩⟩],[⟨.forward,⟨1295,15552⟩⟩,
  ⟨.forward,⟨1943,23328⟩⟩,
  ⟨.forward,⟨2915,34992⟩⟩,
  ⟨.forward,⟨4373,52488⟩⟩,
  ⟨.forward,⟨6560,78732⟩⟩,
  ⟨.forward,⟨3280,39366⟩⟩]⟩
theorem ok13 : valid row13=true := by decide +kernel

def row14 : CutRow := ⟨⟨24,96⟩,1,24,48,⟨575,2304⟩,[],[⟨.backward,⟨767,3072⟩⟩,
  ⟨.lift ⟨255,1024⟩,⟨6905,27648⟩⟩,
  ⟨.forward,⟨10358,41472⟩⟩,
  ⟨.forward,⟨5179,20736⟩⟩,
  ⟨.forward,⟨7769,31104⟩⟩,
  ⟨.drop ⟨287,1152⟩,⟨863,3456⟩⟩,
  ⟨.backward,⟨575,2304⟩⟩]⟩
theorem ok14 : valid row14=true := by decide +kernel

def row15 : CutRow := ⟨⟨56,96⟩,1,24,48,⟨32243,55296⟩,[⟨.forward,⟨2015,3456⟩⟩,
  ⟨.lift ⟨671,1152⟩,⟨18137,31104⟩⟩,
  ⟨.backward,⟨36274,62208⟩⟩,
  ⟨.backward,⟨72548,124416⟩⟩,
  ⟨.backward,⟨48365,82944⟩⟩,
  ⟨.backward,⟨32243,55296⟩⟩],[⟨.backward,⟨5374,9216⟩⟩,
  ⟨.backward,⟨10748,18432⟩⟩,
  ⟨.backward,⟨7165,12288⟩⟩,
  ⟨.backward,⟨14330,24576⟩⟩,
  ⟨.lift ⟨4776,8192⟩,⟨128972,221184⟩⟩,
  ⟨.forward,⟨64486,110592⟩⟩,
  ⟨.forward,⟨32243,55296⟩⟩]⟩
theorem ok15 : valid row15=true := by decide +kernel

def row16 : CutRow := ⟨⟨72,96⟩,3,27,108,⟨29524,39366⟩,[⟨.forward,⟨2915,3888⟩⟩,
  ⟨.forward,⟨4373,5832⟩⟩,
  ⟨.forward,⟨6560,8748⟩⟩,
  ⟨.forward,⟨3280,4374⟩⟩,
  ⟨.forward,⟨1640,2187⟩⟩,
  ⟨.lift ⟨546,729⟩,⟨14762,19683⟩⟩,
  ⟨.backward,⟨29524,39366⟩⟩],[⟨.forward,⟨11663,15552⟩⟩,
  ⟨.forward,⟨17495,23328⟩⟩,
  ⟨.forward,⟨26243,34992⟩⟩,
  ⟨.forward,⟨39365,52488⟩⟩,
  ⟨.forward,⟨59048,78732⟩⟩,
  ⟨.forward,⟨29524,39366⟩⟩]⟩
theorem ok16 : valid row16=true := by decide +kernel

def rows : List CutRow := [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16]
theorem allOK : rows.all valid=true := by simp [rows,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16]
def covers (s : CutRow) (w : Nat) : Bool := decide (w%s.w.d=s.w.a%s.w.d)
theorem coverTable : (List.range 192).all (fun r => rows.any (fun s => covers s r))=true := by decide +kernel
theorem realize {p : Prog} (le : p.a≤p.d) {w : Nat}
    (wp : 0<w) (eq : w%p.d=p.a%p.d) : ∃ t, p.at t=w := by
  by_cases H : p.a=p.d
  · have Z : w%p.d=0 := by rw [eq,H,Nat.mod_self]
    have D := Nat.mod_add_div w p.d
    rw [Z,Nat.zero_add] at D
    have Q : 0<w/p.d := by
      by_cases E : w/p.d=0
      · rw [E,Nat.mul_zero] at D; omega
      · exact Nat.pos_of_ne_zero E
    refine ⟨w/p.d-1,?_⟩
    change p.a+p.d*(w/p.d-1)=w
    rw [H]
    calc
      _=p.d*(1+(w/p.d-1)) := by rw [Nat.mul_add,Nat.mul_one]
      _=p.d*(w/p.d) := congrArg (fun x : Nat => p.d*x) (by omega)
      _=w := D
  · have E : p.a%p.d=p.a := Nat.mod_eq_of_lt (by omega)
    rw [E] at eq
    refine ⟨w/p.d,?_⟩
    change p.a+p.d*(w/p.d)=w
    rw [←eq]; exact Nat.mod_add_div w p.d

theorem high {o w : Nat} {rev : Bool} (LM : WMin o rev) (wp : 0<w)
    (B : 42*(32*w)≤ShadowOrientedPrice43NarrowDual.score o rev)
    (earlier : ∀ m<32*w-1, 0<m → Converges m) :
    Converges (32*w-1) := by
  have H:=List.all_eq_true.mp coverTable (w%192) (List.mem_range.mpr (by omega))
  obtain ⟨s,hs,h⟩:=List.any_eq_true.mp H
  have OK:=List.all_eq_true.mp allOK s hs
  have V:=OK
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at V
  have W := V.1.1.1
  simp only [covers,decide_eq_true_eq] at h
  rw [Nat.mod_mod_of_dvd w W.2.2.1] at h
  obtain ⟨t,E⟩ := realize W.2.1 wp h
  rw [←E] at B earlier ⊢
  exact liftRow s OK t LM B earlier
end ShadowOrientedRegion42HighV2
