import NexoR370ProjectedK1Dyadic
import NexoR370Job101ProjectedBank
namespace NexoR370ProjectedSevenLocal
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
structure Row where
  A : Prog
  J : Prog
  K1 : Prog
  K2 : Prog
  K3 : Prog
  L1 : Prog
def LeafOK (A L : Prog) : Prop :=
  Q19Exact.checkLeaf L ∧ Q19Exact.separate L ∧ AvoidGate L.a L.d ∧ Q19Exact.neq L 167 ∧ Q19Exact.neq L 1021 ∧
  NexoR370CommonRankAudit.check ⟨A.a,A.d,L.a,L.d⟩=true
instance (A L : Prog) : Decidable (LeafOK A L) := by unfold LeafOK; infer_instance
def Good (r : Row) : Prop :=
  LeafOK r.A r.L1 ∧ LeafOK r.A r.K2 ∧ LeafOK r.A r.K3 ∧
  meet (xp r.K1) 13 (xp r.L1) 13=true ∧ meet (yp r.L1) 32 (yp r.K1) 32=true ∧
  meet (xp r.J) 9 (xp r.K1) 4=true ∧ meet (yp r.K1) 28 (xp r.K2) 7=true ∧
  meet (yp r.K2) 0 (xp r.K3) 13=true ∧ meet (yp r.K3) 22 (yp r.J) 35=true ∧
  meet (xp r.A) 17 (xp r.J) 6=true ∧ meet (yp r.J) 39 (yp r.A) 50=true
instance (r : Row) : Decidable (Good r) := by unfold Good; infer_instance
def rows : List Row := [⟨⟨960392620536757245,2462343096264818688⟩,⟨113952835346890629,292162779488452608⟩,⟨865329343415450730,2218611106740436992⟩,⟨24364868354482149,62468894597013504⟩,⟨273795612565044951,701982420492091392⟩,⟨32049234941312989,82170781731127296⟩⟩,
  ⟨⟨5216294268401875965,7387029288794456064⟩,⟨618925540635574149,876488338465357824⟩,⟨4699965824201391210,6655833320221310976⟩,⟨132335797287591909,187406683791040512⟩,⟨1487098561563721431,2105947261476274176⟩,⟨174072808303755229,246512345193381888⟩⟩,
  ⟨⟨4577909021222108157,7387029288794456064⟩,⟨543179634842271621,876488338465357824⟩,⟨4124770352083500138,6655833320221310976⟩,⟨116140157947625445,187406683791040512⟩,⟨1305103119213919959,2105947261476274176⟩,⟨152769272299388893,246512345193381888⟩⟩,
  ⟨⟨2024368032503036925,2462343096264818688⟩,⟨240196011669061509,292162779488452608⟩,⟨1823988463611935850,2218611106740436992⟩,⟨51357600587759589,62468894597013504⟩,⟨577121349814714071,701982420492091392⟩,⟨67555128281923549,82170781731127296⟩⟩,
  ⟨⟨62549369324641975293,1795048117177052823552⟩,⟨7421629270453124997,212986666247081951232⟩,⟨56357997272503417962,1617367496813778567168⟩,⟨1586858454200770533,45539824161222844416⟩,⟨17832022574503034583,511745184538734624768⟩,⟨2087333232314941405,59902499881991798784⟩⟩,
  ⟨⟨66014889237903571965,66483263599150104576⟩,⟨7832821330473910149,7888395046188220416⟩,⟨59480486978286255210,59902499881991798784⟩,⟨1674777639189159909,1686660154119364608⟩,⟨18819997832973385431,18953525353286467584⟩,⟨2202980999195787229,2218611106740436992⟩⟩,
  ⟨⟨138699609523942849533,199449790797450313728⟩,⟨16457033747225640837,23665185138564661248⟩,⟨124970600017994710122,179707499645975396352⟩,⟨3518766861182484453,5059980462358093824⟩,⟨39541478911943638743,56860576059859402752⟩,⟨4628540741407211485,6655833320221310976⟩⟩]
theorem leaf (A L : Prog) (v : Nat) (ok : LeafOK A L)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank (A.at v) → Transfer j) : Transfer (L.at v) := by
  obtain ⟨h,s,g,p,q,pr⟩ := ok
  exact NexoQ19Strict.payExactStrict h s (NexoR370CommonRankAudit.sound ⟨A.a,A.d,L.a,L.d⟩ pr v) ⟨Q19Exact.notPhase v p,Q19Exact.notPhase v q⟩ g get
theorem sound (r : Row) (v : Nat) (ok : Good r)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank (r.A.at v) → Transfer j) : Transfer (r.A.at v) := by
  obtain ⟨l1,l2,l3,x1,y1,hx,h1,h2,hy,xa,ya⟩ := ok
  have p := leaf r.A r.L1 v l1 get
  have p2 := leaf r.A r.K2 v l2 get
  have p3 := leaf r.A r.K3 v l3 get
  have X1 := shift_meet (xp r.K1) 13 (xp r.L1) 13 x1 v
  have Y1 := shift_meet (yp r.L1) 32 (yp r.K1) 32 y1 v
  rw [xp_at,xp_at] at X1
  rw [yp_at,yp_at] at Y1
  have p1 : Transfer (r.K1.at v) := fun H => Y1 (p (X1 H))
  have Hx := shift_meet (xp r.J) 9 (xp r.K1) 4 hx v
  have H1 := shift_meet (yp r.K1) 28 (xp r.K2) 7 h1 v
  have H2 := shift_meet (yp r.K2) 0 (xp r.K3) 13 h2 v
  have Hy := shift_meet (yp r.K3) 22 (yp r.J) 35 hy v
  have XA := shift_meet (xp r.A) 17 (xp r.J) 6 xa v
  have YA := shift_meet (yp r.J) 39 (yp r.A) 50 ya v
  rw [xp_at,xp_at] at Hx XA
  rw [yp_at,xp_at] at H1 H2
  rw [yp_at,yp_at] at Hy YA
  exact fun H => YA (Hy (p3 (H2 (p2 (H1 (p1 (Hx (XA H))))))))
theorem allOK : rows.all (fun r => decide (Good r))=true := by decide +kernel
theorem pay (r : Row) (hr : r∈rows) (v : Nat)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank (r.A.at v) → Transfer j) : Transfer (r.A.at v) :=
  sound r v (of_decide_eq_true (List.all_eq_true.mp allOK r hr)) get
#print axioms sound
#print axioms allOK
#print axioms pay
end NexoR370ProjectedSevenLocal
