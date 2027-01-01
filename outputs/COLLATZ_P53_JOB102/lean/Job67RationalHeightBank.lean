import Job66RedV44Delta1021
namespace RationalHeightBank
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 15000000
set_option maxRecDepth 100000
structure Row where
  s0 : Nat
  sd : Nat
  ja : Nat
  jd : Nat
  ll : Nat
  lx : Nat
  ry : Nat
  rr : Nat
deriving DecidableEq
def s (r : Row) (w : Nat) :=r.s0+r.sd*w
def t (r : Row) (w : Nat) :=Gap54Normalize1021.t (s r w)
def Jp (r : Row) : Prog := ⟨r.ja,r.jd⟩
def O (r : Row) : Prog := ⟨Q19Second.org (t r 0),Q19Second.D*(2048*r.sd)⟩
def Lp (r : Row) : Prog := ⟨Gap54Normalize1021.L.at (s r 0),Gap54Normalize1021.L.d*r.sd⟩
def Rp (r : Row) : Prog := ⟨Gap54Normalize1021.R.at (s r 0),Gap54Normalize1021.R.d*r.sd⟩
theorem orgAt (r : Row) (w : Nat) : (O r).at w=Q19Second.org (t r w) := by
  have E (q : Nat) : Q19Second.org q=Q19Second.A+Q19Second.D*q := by
    unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Q19Second.A Q19Second.D Q19Mask.A Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
    omega
  simp only [O,Prog.at,E,t,s,Gap54Normalize1021.t,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc]
  omega
theorem sliceAt (p : Prog) (r : Row) (w : Nat) :
    (Prog.mk (p.at (s r 0)) (p.d*r.sd)).at w=p.at (s r w) := by
  simp only [Prog.at,s,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc]
  omega
theorem LAt (r : Row) (w : Nat) : (Lp r).at w=Gap54Normalize1021.L.at (s r w) :=
  sliceAt Gap54Normalize1021.L r w
theorem RAt (r : Row) (w : Nat) : (Rp r).at w=Gap54Normalize1021.R.at (s r w) :=
  sliceAt Gap54Normalize1021.R r w
def OK (r : Row) : Prop :=
  Q19Exact.checkLeaf (Jp r) ∧ Q19Exact.separate (Jp r) ∧ Q19Exact.neq (Jp r) 167 ∧ Q19Exact.neq (Jp r) 1021 ∧
  JointGate92V7Last22Guard.AvoidGate (Jp r).a (Jp r).d ∧ AutoRank.high weights522 (Jp r).a (Jp r).d=1 ∧
  4096*(2*(Jp r).a+1)<729*(2*(O r).a+1) ∧ 4096*(Jp r).d≤729*(O r).d ∧
  meet (Lp r) r.ll (xp (Jp r)) r.lx=true ∧ meet (yp (Jp r)) r.ry (Rp r) r.rr=true
instance (r : Row) : Decidable (OK r) := by unfold OK;infer_instance
def rows : List Row := [⟨4482727748950132103,4611686018427387904,2576137249612681097856461000606797150872649091399516279488587,2650247081895882827828252684407555234953213063927564915965952,10,14,66,62⟩, ⟨29851663025291655,144115188075855872,40664119614012259090915257434049476547880321041044264306673,196314598658954283542833532178337424811349115846486290071552,11,21,67,57⟩, ⟨131406769437063,140737488355328,159113877648287382307723813884733142554226854369403092849,170411978002564482242042996682584570148740551950074904576,12,25,60,47⟩, ⟨2742485934025046829447,4722366482869645213696,3320738902782372209015014078064341495452985355598869558360555481,5718077127872545745005839273262009543305144736051255780501880832,13,26,85,72⟩, ⟨226928768928320260487,295147905179352825856,347764240813366098839793245747042770996758132613870913054572785,452308835310230669282688458138889426765348362910304412324855808,14,21,75,68⟩, ⟨16446463611648270584199,18889465931478580854784,29871298983240091058730304400759469783383688706398686645277843265,34308462767235274470035035639572057259830868416307534683011284992,15,27,86,74⟩, ⟨6384234951261364308359,9444732965739290427392,9783724785026531918024358550928244892986281513760098369971159153,14473882729927381417046030660444461656491147613129741194395385856,16,23,80,73⟩, ⟨34212632643284214696327,151115727451828646838272,14746005495256940184904215557179927362965354592944168791040852043,65132472284673216376707137972000077454210164259083835374779236352,21,23,79,77⟩, ⟨4137641151576090823047,9444732965739290427392,4755645264694862093997118396277874024819845105930579294413652209,10855412047445536062784522995333346242368360709847305895796539392,22,27,78,73⟩, ⟨656055962595585640839,1180591620717411303424,754045437387455005876010189207420259521141747840006372468982081,1356926505930692007848065374416668280296045088730913236974567424,23,28,75,70⟩, ⟨776435308939043096967,2361183241434822606848,188241641372135997433586113924188321007032423665602958293205125,572453369689510690810902579832031930749894021808354021848645632,24,22,69,71⟩]
theorem allOK : rows.all (fun r => decide (OK r))=true := by decide +kernel
theorem rowOK (r : Row) (mem : r∈rows) : OK r :=
  of_decide_eq_true (List.all_eq_true.mp allOK r mem)
theorem price (r : Row) (w : Nat) (W : AutoRank.high weights522 (Jp r).a (Jp r).d=1)
    (pa : 4096*(2*(Jp r).a+1)<729*(2*(O r).a+1)) (pd : 4096*(Jp r).d≤729*(O r).d) :
    NewDown (Q19Second.org (t r w)) ((Jp r).at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*(O r).at w+1) (show 1≤AutoRank.wt weights522 ((O r).at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 (Jp r).a (Jp r).d w
  rw [W] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*(Jp r).at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul,Prog.at]
  have H := Nat.mul_le_mul_right w pd
  rw [Nat.mul_assoc,Nat.mul_assoc] at H
  omega
theorem bridge (r : Row) (w : Nat) (H : OK r) (get:Get (Q19Second.org (t r w))) :
    Converges (Gap54Normalize1021.L.at (s r w)) → Converges (Gap54Normalize1021.R.at (s r w)) := by
  obtain ⟨ok,sep,oa,ob,gate,W,pa,pd,l,rh⟩:=H
  have Jpaid := Q19Exact.payExact (p:=Jp r) (w:=w) ok sep (price r w W pa pd) ⟨Q19Exact.notPhase w oa,Q19Exact.notPhase w ob⟩ gate get
  have H1 := shift_meet (Lp r) r.ll (xp (Jp r)) r.lx l w
  have H2 := shift_meet (yp (Jp r)) r.ry (Rp r) r.rr rh w
  rw [LAt,xp_at] at H1
  rw [yp_at,RAt] at H2
  exact fun H => H2 (Jpaid (H1 H))
theorem paid (r : Row) (w : Nat) (H : OK r) (get:Get (Q19Second.org (t r w))) : Transfer (Q19Second.org (t r w)) := by
  apply Gap54Normalize1021.paid (s r w) _ get
  rw [←Gap54Normalize1021.diff54]
  exact bridge r w H get
#print axioms paid
#print axioms allOK
end RationalHeightBank
