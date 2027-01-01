import NexoR370ParameterClosure
namespace NexoR370OccurrenceColorPay
open Pruned370 NexoReserveMinimalOneArm NexoR370ComponentExtractor

set_option maxHeartbeats 0
set_option maxRecDepth 8192
def XP (p:Prog) : Prog := ⟨81*p.a+2,81*p.d⟩
def YP (p:Prog) : Prog := ⟨729*p.a+20,729*p.d⟩
theorem xpEval (p : Prog) (v : Nat) : (XP p).eval v=3*(27*p.eval v)+2 := by
  simp [XP,Prog.eval,Nat.mul_add,Nat.mul_assoc]; omega
theorem ypEval (p : Prog) (v : Nat) : (YP p).eval v=27*(27*p.eval v)+20 := by
  simp [YP,Prog.eval,Nat.mul_add,Nat.mul_assoc]; omega
theorem xJoin (p q : Prog) (t u : Nat) (h : meet p t (XP q) u=true) (v : Nat) (bad : MinimalBad (p.eval v)) :
    Transfer (27*q.eval v) := by
  intro hx
  have E := meet_sound p t (XP q) u h v
  have H : Conv (p.eval v) := by
    apply (conv_shift _ t).mp
    rw [E]
    apply (conv_shift _ u).mpr
    rwa [xpEval]
  exact (bad.2.1 H).elim
theorem yLow (p q m : Prog) (t u : Nat) (h : meet (YP q) t m u=true)
    (pos : 0<m.a) (a : m.a<p.a) (d : m.d≤p.d)
    (v : Nat) (bad : MinimalBad (p.eval v)) :
    Transfer (27*q.eval v) := by
  intro _
  have P : 0<m.eval v := by unfold Prog.eval; omega
  have T := Nat.mul_le_mul_right v d
  have L : m.eval v<p.eval v := by unfold Prog.eval; omega
  have H := bad.2.2 _ P L
  have E := meet_sound (YP q) t m u h v
  have CY : Conv ((YP q).eval v) := by
    apply (conv_shift _ t).mp
    rw [E]
    exact (conv_shift _ u).mpr H
  rw [ypEval] at CY
  exact CY
structure Route where
  a : Nat
  d : Nat
  x : Nat
  y : Nat
  t : Nat
  u : Nat
  k : Bool
  m : Nat
  e : Nat
def N (r : Route) : Prog := ⟨r.a,r.d⟩
def S (r : Route) : Prog := ⟨r.x,r.y⟩
def M (r : Route) : Prog := ⟨r.m,r.e⟩
def Good (r : Route) : Prop :=
  if r.k then meet (N r) r.t (XP (S r)) r.u=true
  else meet (YP (S r)) r.t (M r) r.u=true ∧ 0<r.m ∧ r.m<r.a ∧ r.e≤r.d
instance (r : Route) : Decidable (Good r) := by unfold Good; split <;> infer_instance
theorem sound (r : Route) (G : Good r) (v : Nat) (bad : MinimalBad ((N r).eval v)) :
    Transfer (27*(S r).eval v) := by
  unfold Good at G
  split at G
  · exact xJoin (N r) (S r) r.t r.u G v bad
  · exact yLow (N r) (S r) (M r) r.t r.u G.1 G.2.1 G.2.2.1 G.2.2.2 v bad
def bank0 (i : Fin 26) : Route := [⟨29979,32768,67456,73728,14,12,true,0,0⟩,⟨27931,32768,893844,1048576,19,1,false,22371,26244⟩,⟨23323,32768,2460,3456,7,7,false,22139,31104⟩,⟨15131,32768,68096,147456,15,14,true,0,0⟩,⟨15131,32768,8512,18432,9,5,false,14363,31104⟩,⟨64283,65536,6780,6912,8,8,false,61019,62208⟩,⟨1819,262144,972,139968,6,10,false,1727,248832⟩,⟨67355,131072,191808,373248,9,9,false,63935,124416⟩,⟨67355,131072,21312,41472,9,1,false,60689,118098⟩,⟨83739,262144,357696,1119744,9,10,false,79487,248832⟩,⟨214811,524288,172044,419904,6,11,false,203903,497664⟩,⟨182043,1048576,218700,1259712,6,12,false,172799,995328⟩,⟨706331,1048576,94284,139968,6,7,false,565703,839808⟩,⟨444187,524288,2846016,3359232,9,11,false,421631,497664⟩,⟨444187,524288,316224,373248,9,6,false,355751,419904⟩,⟨75547,131072,26892,46656,6,9,false,71711,124416⟩,⟨42779,65536,81216,124416,9,8,false,40607,62208⟩,⟨5915,32768,7488,41472,9,7,false,5615,31104⟩,⟨55067,65536,13068,15552,6,8,false,52271,62208⟩,⟨24347,32768,3852,5184,6,7,false,23111,31104⟩,⟨16155,16384,13632,13824,9,6,false,15335,15552⟩,⟨22619,65536,34745478,100663296,25,6,false,16103,46656⟩,⟨14427,524288,3852,139968,6,9,false,10271,373248⟩,⟨145499,262144,207168,373248,9,8,false,103583,186624⟩,⟨178267,524288,380736,1119744,9,9,false,126911,373248⟩,⟨374875,1048576,1200960,3359232,9,10,false,266879,746496⟩][i.val]'(by exact i.isLt)
theorem good0 : ∀ i : Fin 26, Good (bank0 i) := by decide +kernel
theorem paid0 (i : Fin 26) (v : Nat) (bad : MinimalBad ((N (bank0 i)).eval v)) : Transfer (27*(S (bank0 i)).eval v) := sound _ (good0 i) v bad
def bank1 (i : Fin 26) : Route := [⟨505947,2097152,2431296,10077696,9,11,false,360191,1492992⟩,⟨505947,2097152,270144,1119744,9,5,false,455867,1889568⟩,⟨161883,262144,28812,46656,6,8,false,115247,186624⟩,⟨96347,131072,91456,124416,9,7,false,68591,93312⟩,⟨20731,65536,13120,41472,9,6,false,14759,46656⟩,⟨340219,524288,90828,139968,6,9,false,242207,373248⟩,⟨209147,262144,297792,373248,9,8,false,148895,186624⟩,⟨307451,2097152,1477440,10077696,9,11,false,218879,1492992⟩,⟨307451,2097152,164160,1119744,9,5,false,277019,1889568⟩,⟨176379,1048576,565056,3359232,9,10,false,125567,746496⟩,⟨176379,1048576,62784,373248,9,2,false,119191,708588⟩,⟨766203,1048576,306828,419904,6,10,false,545471,746496⟩,⟨504059,524288,1076544,1119744,9,9,false,358847,373248⟩,⟨504059,524288,119616,124416,9,1,false,340625,354294⟩,⟨28923,131072,27456,124416,9,7,false,20591,93312⟩,⟨225531,262144,40140,46656,6,8,false,160559,186624⟩,⟨203079,262144,8224767,10616832,18,17,true,0,0⟩,⟨301383,524288,80460,139968,6,9,false,214559,373248⟩,⟨121159,131072,115008,124416,9,7,false,86255,93312⟩,⟨14663,131072,1740,15552,6,1,false,13213,118098⟩,⟨47431,65536,30016,41472,9,6,false,33767,46656⟩,⟨13127,32768,4154,10368,15,7,true,0,0⟩,⟨106663,262144,151872,373248,9,8,false,75935,186624⟩,⟨178087,524288,5698846,16777216,24,6,false,142631,419904⟩,⟨243623,524288,11100159,23887872,19,15,true,0,0⟩,⟨17255,32768,621236,1179648,17,7,false,16379,31104⟩][i.val]'(by exact i.isLt)
theorem good1 : ∀ i : Fin 26, Good (bank1 i) := by decide +kernel
theorem paid1 (i : Fin 26) (v : Nat) (bad : MinimalBad ((N (bank1 i)).eval v)) : Transfer (27*(S (bank1 i)).eval v) := sound _ (good1 i) v bad
def bank2 (i : Fin 26) : Route := [⟨41831,65536,141184,221184,15,12,true,0,0⟩,⟨41831,65536,21418310,33554432,25,8,false,39707,62208⟩,⟨18279,32768,2892,5184,6,7,false,17351,31104⟩,⟨10087,16384,8512,13824,9,6,false,9575,15552⟩,⟨3943,65536,7488,124416,9,8,false,3743,62208⟩,⟨28519,131072,81216,373248,9,9,false,27071,124416⟩,⟨94055,131072,11427839,15925248,16,15,true,0,0⟩,⟨16231,65536,3852,15552,6,8,false,15407,62208⟩,⟨32615,32768,41280,41472,9,7,false,30959,31104⟩,⟨6887,65536,17,162,0,5,false,4903,46656⟩,⟨2287,16384,286,2048,10,5,false,2171,15552⟩,⟨43247,65536,5406,8192,10,5,false,41051,62208⟩,⟨26863,32768,3358,4096,10,5,false,25499,31104⟩,⟨34031,65536,4254,8192,13,8,false,32303,62208⟩,⟨17647,32768,22336,41472,9,7,false,16751,31104⟩,⟨5359,65536,3392,41472,9,6,false,3815,46656⟩,⟨13551,262144,57888,1119744,18,9,true,0,0⟩,⟨144623,262144,18078,32768,15,8,false,102959,186624⟩,⟨29935,524288,191808,3359232,9,11,false,28415,497664⟩,⟨29935,524288,21312,373248,9,6,false,23975,419904⟩,⟨292079,1048576,38988,139968,6,7,false,233927,839808⟩,⟨816367,1048576,148783103,191102976,18,16,true,0,0⟩,⟨816367,1048576,980748,1259712,6,12,false,774911,995328⟩,⟨423151,1048576,4066848,10077696,20,9,true,0,0⟩,⟨193775,262144,827712,1119744,9,10,false,183935,248832⟩,⟨128239,262144,182592,373248,9,8,false,91295,186624⟩][i.val]'(by exact i.isLt)
theorem good2 : ∀ i : Fin 26, Good (bank2 i) := by decide +kernel
theorem paid2 (i : Fin 26) (v : Nat) (bad : MinimalBad ((N (bank2 i)).eval v)) : Transfer (27*(S (bank2 i)).eval v) := sound _ (good2 i) v bad
def bank3 (i : Fin 26) : Route := [⟨11503,65536,1820,10368,7,8,false,10919,62208⟩,⟨1439,8192,1440,8192,10,10,true,0,0⟩,⟨30111,32768,30112,32768,10,10,true,0,0⟩,⟨62399,65536,124800,131072,11,12,true,0,0⟩,⟨27583,32768,4364,5184,6,7,false,26183,31104⟩,⟨11007,16384,774,1152,6,8,false,9287,13824⟩,⟨1791,2048,1344,1536,9,6,false,1511,1728⟩,⟨4607,16384,972,3456,6,8,false,3887,13824⟩,⟨29183,32768,3078,3456,6,9,false,24623,27648⟩,⟨2559,4096,2880,4608,9,7,false,2159,3456⟩,⟨3071,32768,972,10368,6,9,false,2591,27648⟩,⟨19455,65536,3078,10368,6,10,false,16415,55296⟩,⟨7167,8192,12096,13824,9,8,false,6047,6912⟩,⟨2047,32768,972,15552,6,10,false,1727,27648⟩,⟨10239,16384,25920,41472,9,9,false,8639,13824⟩,⟨45055,65536,32076,46656,6,11,false,38015,55296⟩,⟨28671,32768,108864,124416,9,10,false,24191,27648⟩,⟨73727,131072,78732,139968,6,12,false,62207,110592⟩,⟨40959,65536,233280,373248,9,11,false,34559,55296⟩,⟨40959,65536,25920,41472,9,6,false,29159,46656⟩,⟨180223,262144,32076,46656,6,8,false,128303,186624⟩,⟨114687,131072,979776,1119744,9,12,false,96767,110592⟩,⟨114687,131072,108864,124416,9,7,false,81647,93312⟩,⟨294911,524288,78732,139968,6,9,false,209951,373248⟩,⟨163839,262144,2099520,3359232,9,13,false,138239,221184⟩,⟨163839,262144,233280,373248,9,8,false,116639,186624⟩][i.val]'(by exact i.isLt)
theorem good3 : ∀ i : Fin 26, Good (bank3 i) := by decide +kernel
theorem paid3 (i : Fin 26) (v : Nat) (bad : MinimalBad ((N (bank3 i)).eval v)) : Transfer (27*(S (bank3 i)).eval v) := sound _ (good3 i) v bad

#print axioms paid0
#print axioms paid1
#print axioms paid2
#print axioms paid3
end NexoR370OccurrenceColorPay
