import K16Rest28Q19HighThreeUnion
import GapSixPortableSuffix
namespace GapSixLocal
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open NexoGapSixPortable (Trail DP)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem absorbed {i : Nat} (h : HostAll.Cut i) :
    K16Rest28Q19PairHeightUnion.Candidate i ∧ K16Rest28Q19HighThreeUnion.Candidate i := by
  constructor <;> (repeat first | exact h | apply Or.inl)

theorem iterEq (k n : Nat) : NexoGapSixPortable.iter k n = orbit n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [NexoGapSixPortable.iter,ih,show k+1=1+k by omega,orbit_add]
    apply congrArg (fun x => orbit x k)
    change NexoGapSixPortable.F n = shortcut n
    unfold NexoGapSixPortable.F shortcut
    split <;> (try split) <;> omega

theorem cv (n : Nat) : NexoGapSixPortable.C n ↔ Converges n := by
  unfold NexoGapSixPortable.C Converges
  simp only [iterEq]

theorem adapt (j : Nat) (p : Transfer j) : NexoGapSixPortable.P j :=
  fun h => (cv _).mpr (p ((cv _).mp h))

def Guard (s : Nat) := ∃ a b c e d : Nat,
    Trail s a ∧ s%3=2 ∧ d%65536=0 ∧
    32*b=27*a+76 ∧ 32*c=27*b+76 ∧ 32*e=27*c+76 ∧ 32*(48*d+2)=27*e+49 ∧
    a%32=28 ∧ b%32=28 ∧ c%32=28 ∧ e%32=29

def j : Prog := ⟨53423931005965,89060441849856⟩
def k : Prog := ⟨556499281311,927712935936⟩

private theorem price (p : Prog) (t org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (small : 4096*(2*p.at t+1)<729*(2*org+1)) : NewDown org (p.at t) := by
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bound := AutoRank.upper weights522 p.a p.d t
  rw [w] at bound
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bound
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi)
    (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))

theorem bridge (s org : Nat) (g : Guard s) (ho : 174*s ≤ org) (get : Get org) :
    Converges (s-6) → Converges s := by
  obtain ⟨a,b,c,e,d,tr,hs,hd,h1,h2,h3,h4,ra,rb,rc,re⟩ := g
  obtain ⟨t,dt,_,_,lift⟩ := NexoGapSixPortable.arbitrary_prefix s a b c e d org
    tr hs hd h1 h2 h3 h4 ra rb rc re ho
  have hb : 15000*DP t ≤ org := by
    have h := NexoGapSixPortable.suffix_budget a d
      (by rw [dt];exact NexoGapSixPortable.dp_pos t) (NexoGapSixPortable.suffix_eq a b c e d h1 h2 h3 h4)
    rw [←dt]
    exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left 174 (NexoGapSixPortable.trail_le tr)) ho)
  clear h1 h2 h3 h4 ra rb rc re tr hs hd dt ho
  unfold DP at hb
  have hj := Q19Exact.payExact (p:=j) (w:=t) (by decide +kernel) (by decide +kernel)
    (price j t org (by decide +kernel) (by dsimp [j,Prog.at];omega))
    (by dsimp [j,Prog.at];omega) (by decide +kernel) get
  have hk := Q19Exact.payExact (p:=k) (w:=t) (by decide +kernel) (by decide +kernel)
    (price k t org (by decide +kernel) (by dsimp [k,Prog.at];omega))
    (by dsimp [k,Prog.at];omega) (by decide +kernel) get
  exact fun h => (cv _).mp (lift (adapt _ hj) (adapt _ hk) ((cv _).mpr h))

namespace Mode1
def org : Prog := ⟨89296063004854318552147,516973857746991213182976⟩
def s0 : Prog := ⟨510293682411526733624,2954312706550833698643⟩
def sm : Prog := ⟨510293682411526733618,2954312706550833698643⟩
def T : Prog := ⟨332380945228,1099511627776⟩
def E1 : Prog := ⟨11011771363304924950527,63751947518740210384896⟩
def E2 : Prog := ⟨1376471420413115618815,7968993439842526298112⟩
def HB : Prog := ⟨66294692018110468851,383808888404050968576⟩
def HJ : Prog := ⟨2684935026733473988563,15544259980364064227328⟩
def ExitLeaf : Prog := ⟨784828678753602409149,4543715546604414959616⟩
def H103 : Prog := ⟨132589384036220937703,767617776808101937152⟩
def outerL : Prog := ⟨12728580867477210019562,73691306573577785966592⟩
def outerR : Prog := ⟨157142973672558148391,909769216957750444032⟩
def gapL : Prog := ⟨251712658756263186422,1457274373159131021312⟩
def gapR : Prog := ⟨251712658756263186427,1457274373159131021312⟩

theorem host (t : Nat) : HostAll.Cut (org.at t) := by
  refine ⟨15022721568+86973087744*t,?_⟩
  unfold Frontier2047HostPartition.H
  dsimp [org,Prog.at];omega

theorem transfer (t : Nat) (g : Guard (s0.at t)) (get : Get (org.at t)) :
    Transfer (org.at t) := by
  have mid := bridge _ _ g (by dsimp [s0,org,Prog.at];omega) get
  clear g
  have pE1 := Q19Exact.payExact (p:=E1) (w:=t) (by decide +kernel) (by decide +kernel)
    (price E1 t (org.at t) (by decide +kernel) (by dsimp [E1,org,Prog.at];omega))
    (by dsimp [E1,Prog.at];omega) (by decide +kernel) get
  have pHB := Q19Exact.payExact (p:=HB) (w:=t) (by decide +kernel) (by decide +kernel)
    (price HB t (org.at t) (by decide +kernel) (by dsimp [HB,org,Prog.at];omega))
    (by dsimp [HB,Prog.at];omega) (by decide +kernel) get
  have pHJ := Q19Exact.payExact (p:=HJ) (w:=t) (by decide +kernel) (by decide +kernel)
    (price HJ t (org.at t) (by decide +kernel) (by dsimp [HJ,org,Prog.at];omega))
    (by dsimp [HJ,Prog.at];omega) (by decide +kernel) get
  have pE2 := Q19Exact.payExact (p:=E2) (w:=t) (by decide +kernel) (by decide +kernel)
    (price E2 t (org.at t) (by decide +kernel) (by dsimp [E2,org,Prog.at];omega))
    (by dsimp [E2,Prog.at];omega) (by decide +kernel) get
  have pExitLeaf := Q19Exact.payExact (p:=ExitLeaf) (w:=t) (by decide +kernel) (by decide +kernel)
    (price ExitLeaf t (org.at t) (by decide +kernel) (by dsimp [ExitLeaf,org,Prog.at];omega))
    (by dsimp [ExitLeaf,Prog.at];omega) (by decide +kernel) get
  have h0 := shift_meet (xp org) 0 (xp E1) 16 (by decide +kernel) t
  have h1 := shift_meet (yp E1) 41 outerL 0 (by decide +kernel) t
  have h2 := shift_meet outerL 6 (xp H103) 1 (by decide +kernel) t
  have h3 := shift_meet (xp H103) 7 (xp HB) 6 (by decide +kernel) t
  have h4 := shift_meet (yp HB) 6 (yp H103) 7 (by decide +kernel) t
  have h5 := shift_meet (yp H103) 7 gapL 0 (by decide +kernel) t
  have h6 := shift_meet gapL 18 sm 0 (by decide +kernel) t
  have h7 := shift_meet s0 0 (xp HJ) 23 (by decide +kernel) t
  have h8 := shift_meet (yp HJ) 16 gapR 11 (by decide +kernel) t
  have h9 := shift_meet gapR 0 outerR 12 (by decide +kernel) t
  have h10 := shift_meet outerR 0 (xp E2) 38 (by decide +kernel) t
  have h11 := shift_meet (yp E2) 37 (xp ExitLeaf) 14 (by decide +kernel) t
  have h12 := shift_meet (yp ExitLeaf) 0 (yp org) 10 (by decide +kernel) t
  simp only [xp_at,yp_at] at h0 h1 h2 h3 h4 h5 h7 h8 h10 h11 h12
  rw [show sm.at t=s0.at t-6 by dsimp [sm,s0,Prog.at];omega] at h6
  intro start
  have h := h6 (h5 (h4 (pHB (h3 (h2 (h1 (pE1 (h0 start))))))))
  exact h12 (pExitLeaf (h11 (pE2 (h10 (h9 (h8 (pHJ (h7 (mid h)))))))))

theorem witness (q : Nat) : Guard (s0.at (T.at q)) := by
  refine ⟨_, 828526429605628731995556047712476+2740754114667304350596583389134848*q, 699069174979749242621250415257404+2312511284250538045815867234582528*q, 589839616389163423461680037873437+1951181396086391476157137979179008*q, 10368274506840763303037344415744+34298110478081100166824691040256*q, Trail.stop _, ?_⟩
  dsimp [s0,T,Prog.at]
  repeat' constructor <;> omega

theorem no_delta (t : Nat) :
    K16Rest28Q19PairHeightUnion.Candidate (org.at t) ∧
    K16Rest28Q19HighThreeUnion.Candidate (org.at t) := absorbed (host t)
end Mode1

namespace Mode2
def org : Prog := ⟨376503761753182770320467,1550921573240973639548928⟩
def s0 : Prog := ⟨2151578519384212121759,8862938119652501095929⟩
def sm : Prog := ⟨2151578519384212121753,8862938119652501095929⟩
def T : Prog := ⟨925246706021,1099511627776⟩
def E1 : Prog := ⟨46429519984827264053247,191255842556220631154688⟩
def E2 : Prog := ⟨5803689998103408006655,23906980319527578894336⟩
def HB : Prog := ⟨279521852242583229171,1151426665212152905728⟩
def HJ : Prog := ⟨11320635015824620781523,46632779941092192681984⟩
def ExitLeaf : Prog := ⟨3309115093533832942269,13631146639813244878848⟩
def H103 : Prog := ⟨559043704485166458343,2302853330424305811456⟩
def outerL : Prog := ⟨53668195630575980001002,221073919720733357899776⟩
def outerR : Prog := ⟨662570316426863950631,2729307650873251332096⟩
def gapL : Prog := ⟨1061309532733558198262,4371823119477393063936⟩
def gapR : Prog := ⟨1061309532733558198267,4371823119477393063936⟩

theorem host (t : Nat) : HostAll.Cut (org.at t) := by
  refine ⟨63341103648+260919263232*t,?_⟩
  unfold Frontier2047HostPartition.H
  dsimp [org,Prog.at];omega

theorem transfer (t : Nat) (g : Guard (s0.at t)) (get : Get (org.at t)) :
    Transfer (org.at t) := by
  have mid := bridge _ _ g (by dsimp [s0,org,Prog.at];omega) get
  clear g
  have pE1 := Q19Exact.payExact (p:=E1) (w:=t) (by decide +kernel) (by decide +kernel)
    (price E1 t (org.at t) (by decide +kernel) (by dsimp [E1,org,Prog.at];omega))
    (by dsimp [E1,Prog.at];omega) (by decide +kernel) get
  have pHB := Q19Exact.payExact (p:=HB) (w:=t) (by decide +kernel) (by decide +kernel)
    (price HB t (org.at t) (by decide +kernel) (by dsimp [HB,org,Prog.at];omega))
    (by dsimp [HB,Prog.at];omega) (by decide +kernel) get
  have pHJ := Q19Exact.payExact (p:=HJ) (w:=t) (by decide +kernel) (by decide +kernel)
    (price HJ t (org.at t) (by decide +kernel) (by dsimp [HJ,org,Prog.at];omega))
    (by dsimp [HJ,Prog.at];omega) (by decide +kernel) get
  have pE2 := Q19Exact.payExact (p:=E2) (w:=t) (by decide +kernel) (by decide +kernel)
    (price E2 t (org.at t) (by decide +kernel) (by dsimp [E2,org,Prog.at];omega))
    (by dsimp [E2,Prog.at];omega) (by decide +kernel) get
  have pExitLeaf := Q19Exact.payExact (p:=ExitLeaf) (w:=t) (by decide +kernel) (by decide +kernel)
    (price ExitLeaf t (org.at t) (by decide +kernel) (by dsimp [ExitLeaf,org,Prog.at];omega))
    (by dsimp [ExitLeaf,Prog.at];omega) (by decide +kernel) get
  have h0 := shift_meet (xp org) 0 (xp E1) 16 (by decide +kernel) t
  have h1 := shift_meet (yp E1) 41 outerL 0 (by decide +kernel) t
  have h2 := shift_meet outerL 6 (xp H103) 1 (by decide +kernel) t
  have h3 := shift_meet (xp H103) 7 (xp HB) 6 (by decide +kernel) t
  have h4 := shift_meet (yp HB) 6 (yp H103) 7 (by decide +kernel) t
  have h5 := shift_meet (yp H103) 7 gapL 0 (by decide +kernel) t
  have h6 := shift_meet gapL 18 sm 0 (by decide +kernel) t
  have h7 := shift_meet s0 0 (xp HJ) 23 (by decide +kernel) t
  have h8 := shift_meet (yp HJ) 16 gapR 11 (by decide +kernel) t
  have h9 := shift_meet gapR 0 outerR 12 (by decide +kernel) t
  have h10 := shift_meet outerR 0 (xp E2) 38 (by decide +kernel) t
  have h11 := shift_meet (yp E2) 37 (xp ExitLeaf) 14 (by decide +kernel) t
  have h12 := shift_meet (yp ExitLeaf) 0 (yp org) 10 (by decide +kernel) t
  simp only [xp_at,yp_at] at h0 h1 h2 h3 h4 h5 h7 h8 h10 h11 h12
  rw [show sm.at t=s0.at t-6 by dsimp [sm,s0,Prog.at];omega] at h6
  intro start
  have h := h6 (h5 (h4 (pHB (h3 (h2 (h1 (pE1 (h0 start))))))))
  exact h12 (pExitLeaf (h11 (pE2 (h10 (h9 (h8 (pHJ (h7 (mid h)))))))))

theorem witness (q : Nat) : Guard (s0.at (T.at q)) := by
  refine ⟨_, 6919091128866305066654630245789916+8222262344001913051789750167404544*q, 5837983139980944899989844269885244+6937533852751614137447601703747584*q, 4925798274358922259366431102715677+5853544188259174428471413937537024*q, 86586297791465430340425546727424+102894331434243300500474073120768*q, Trail.stop _, ?_⟩
  dsimp [s0,T,Prog.at]
  repeat' constructor <;> omega

theorem no_delta (t : Nat) :
    K16Rest28Q19PairHeightUnion.Candidate (org.at t) ∧
    K16Rest28Q19HighThreeUnion.Candidate (org.at t) := absorbed (host t)
end Mode2

namespace Mode3
def org : Prog := ⟨1295568397747833815979091,4652764719722920918646784⟩
def s0 : Prog := ⟨7403689997696805363791,26588814358957503287787⟩
def sm : Prog := ⟨7403689997696805363785,26588814358957503287787⟩
def T : Prog := ⟨1054997538151,1099511627776⟩
def E1 : Prog := ⟨159766315573698749181951,573767527668661893464064⟩
def E2 : Prog := ⟨19970789446712343647743,71720940958582736683008⟩
def HB : Prog := ⟨961848764960896062195,3454279995636458717184⟩
def HJ : Prog := ⟨38954874980916290518995,139898339823276578045952⟩
def ExitLeaf : Prog := ⟨11386831620830570648253,40893439919439734636544⟩
def H103 : Prog := ⟨1923697529921792124391,6908559991272917434368⟩
def outerL : Prog := ⟨184674962872492043941610,663221759162200073699328⟩
def outerR : Prog := ⟨2279937813240642517799,8187922952619753996288⟩
def gapL : Prog := ⟨3652019529460902236150,13115469358432179191808⟩
def gapR : Prog := ⟨3652019529460902236155,13115469358432179191808⟩

theorem host (t : Nat) : HostAll.Cut (org.at t) := by
  refine ⟨217959926304+782757789696*t,?_⟩
  unfold Frontier2047HostPartition.H
  dsimp [org,Prog.at];omega

theorem transfer (t : Nat) (g : Guard (s0.at t)) (get : Get (org.at t)) :
    Transfer (org.at t) := by
  have mid := bridge _ _ g (by dsimp [s0,org,Prog.at];omega) get
  clear g
  have pE1 := Q19Exact.payExact (p:=E1) (w:=t) (by decide +kernel) (by decide +kernel)
    (price E1 t (org.at t) (by decide +kernel) (by dsimp [E1,org,Prog.at];omega))
    (by dsimp [E1,Prog.at];omega) (by decide +kernel) get
  have pHB := Q19Exact.payExact (p:=HB) (w:=t) (by decide +kernel) (by decide +kernel)
    (price HB t (org.at t) (by decide +kernel) (by dsimp [HB,org,Prog.at];omega))
    (by dsimp [HB,Prog.at];omega) (by decide +kernel) get
  have pHJ := Q19Exact.payExact (p:=HJ) (w:=t) (by decide +kernel) (by decide +kernel)
    (price HJ t (org.at t) (by decide +kernel) (by dsimp [HJ,org,Prog.at];omega))
    (by dsimp [HJ,Prog.at];omega) (by decide +kernel) get
  have pE2 := Q19Exact.payExact (p:=E2) (w:=t) (by decide +kernel) (by decide +kernel)
    (price E2 t (org.at t) (by decide +kernel) (by dsimp [E2,org,Prog.at];omega))
    (by dsimp [E2,Prog.at];omega) (by decide +kernel) get
  have pExitLeaf := Q19Exact.payExact (p:=ExitLeaf) (w:=t) (by decide +kernel) (by decide +kernel)
    (price ExitLeaf t (org.at t) (by decide +kernel) (by dsimp [ExitLeaf,org,Prog.at];omega))
    (by dsimp [ExitLeaf,Prog.at];omega) (by decide +kernel) get
  have h0 := shift_meet (xp org) 0 (xp E1) 16 (by decide +kernel) t
  have h1 := shift_meet (yp E1) 41 outerL 0 (by decide +kernel) t
  have h2 := shift_meet outerL 6 (xp H103) 1 (by decide +kernel) t
  have h3 := shift_meet (xp H103) 7 (xp HB) 6 (by decide +kernel) t
  have h4 := shift_meet (yp HB) 6 (yp H103) 7 (by decide +kernel) t
  have h5 := shift_meet (yp H103) 7 gapL 0 (by decide +kernel) t
  have h6 := shift_meet gapL 18 sm 0 (by decide +kernel) t
  have h7 := shift_meet s0 0 (xp HJ) 23 (by decide +kernel) t
  have h8 := shift_meet (yp HJ) 16 gapR 11 (by decide +kernel) t
  have h9 := shift_meet gapR 0 outerR 12 (by decide +kernel) t
  have h10 := shift_meet outerR 0 (xp E2) 38 (by decide +kernel) t
  have h11 := shift_meet (yp E2) 37 (xp ExitLeaf) 14 (by decide +kernel) t
  have h12 := shift_meet (yp ExitLeaf) 0 (yp org) 10 (by decide +kernel) t
  simp only [xp_at,yp_at] at h0 h1 h2 h3 h4 h5 h7 h8 h10 h11 h12
  rw [show sm.at t=s0.at t-6 by dsimp [sm,s0,Prog.at];omega] at h6
  intro start
  have h := h6 (h5 (h4 (pHB (h3 (h2 (h1 (pE1 (h0 start))))))))
  exact h12 (pExitLeaf (h11 (pE2 (h10 (h9 (h8 (pHJ (h7 (mid h)))))))))

theorem witness (q : Nat) : Guard (s0.at (T.at q)) := by
  refine ⟨_, 23668144051833164986967084290502876+24666787032005739155369250502213632*q, 19969996543734232957753477370111804+20812601558254842412342805111242752*q, 16849684583775759058104496531031837+17560632564777523285414241812611072*q, 296185861824183264693243103084544+308682994302729901501422219362304*q, Trail.stop _, ?_⟩
  dsimp [s0,T,Prog.at]
  repeat' constructor <;> omega

theorem no_delta (t : Nat) :
    K16Rest28Q19PairHeightUnion.Candidate (org.at t) ∧
    K16Rest28Q19HighThreeUnion.Candidate (org.at t) := absorbed (host t)
end Mode3
end GapSixLocal
