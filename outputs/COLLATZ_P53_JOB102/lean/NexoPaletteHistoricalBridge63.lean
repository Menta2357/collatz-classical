import Job93Shared29BankDelta1021
namespace NexoPaletteHistoricalBridge63
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
open TerrasClock
open Base0Variable620 (Path)
open CollatzResidualBase0Rank0Phase63
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm
theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm
def leaf (c d : Nat) (M : Prog) : Prog := ⟨c+d*M.a,d*M.d⟩
theorem leaf_at (c d : Nat) (M : Prog) (v : Nat) : (leaf c d M).at v=c+d*M.at v := by
  simp only [leaf,Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
def Good (O J : Prog) : Prop :=
  Q19Exact.checkLeaf J ∧ Q19Exact.separate J ∧ AvoidGate J.a J.d ∧
  AutoRank.check weights522 ⟨O.a,O.d,J.a,J.d⟩ = true ∧ Q19Exact.neq J 167 ∧ Q19Exact.neq J 1021
instance (O J : Prog) : Decidable (Good O J) := by unfold Good; infer_instance
theorem payLeaf (O J : Prog) (h : Good O J) (v : Nat) (get : Get (O.at v)) : Transfer (J.at v) := by
  rcases h with ⟨hc,hs,hg,hr,h167,h1021⟩
  exact Q19Exact.payExact hc hs (AutoRank.sound weights522 ⟨O.a,O.d,J.a,J.d⟩ hr v)
     ⟨Q19Exact.notPhase v h167,Q19Exact.notPhase v h1021⟩ hg get
theorem payHistory (O M : Prog) (hb : Good O (leaf 1813 4608 M)) (hf : Good O (leaf 87051 221184 M))
    (hs : Good O (leaf 146899 373248 M)) (hu : Good O (leaf 38685 98304 M))
    (v : Nat) (get : Get (O.at v)) : Transfer ((leaf 63 162 M).at v) := by
  have p1 := payLeaf O _ hb v get
  have p2 := payLeaf O _ hf v get
  have p3 := payLeaf O _ hs v get
  have pu := payLeaf O _ hu v get
  rw [leaf_at] at p1 p2 p3 pu ⊢
  let j := M.at v
  change Transfer (b j) at p1
  change Transfer (cFirst j) at p2
  change Transfer (cSecond j) at p3
  change Transfer (u j) at pu
  change Transfer (a j)
  have pc : Transfer (c j) := by
    intro h
    have h1 := p2 ((meeting (cX12 j) (cFirstX j)).mp h)
    have h2 := p3 ((meeting (cFirstY j) (cSecondX j)).mp h1)
    exact (meeting (cSecondY j) (cY12 j)).mp h2
  intro hx
  have hb' := p1 ((meeting (aX j) (bX j)).mp hx)
  have hc' := pc ((meeting (bY j) (cX j)).mp hb')
  have hu' := pu ((meeting (cYZero j) (uX j)).mp hc')
  exact (meeting (uY j) (aY j)).mp hu'
theorem paidOf (O J1 J0 M : Prog)
    (g1 : Good O J1) (gb : Good O (leaf 1813 4608 M)) (gf : Good O (leaf 87051 221184 M))
    (gs : Good O (leaf 146899 373248 M)) (gu : Good O (leaf 38685 98304 M))
    (hx : meet (xp O) 53 (xp J1) 9 = true)
    (hm : meet (yp J1) 21 (xp (leaf 63 162 M)) 6 = true)
    (hy : meet (yp (leaf 63 162 M)) 4 (yp J0) 34 = true)
    (he : meet (yp J0) 7 (yp O) 36 = true)
    (v : Nat) (get : Get (O.at v)) : Transfer (O.at v) := by
  have Hx := shift_meet (xp O) 53 (xp J1) 9 hx v
  have Hm := shift_meet (yp J1) 21 (xp (leaf 63 162 M)) 6 hm v
  have Hy := shift_meet (yp (leaf 63 162 M)) 4 (yp J0) 34 hy v
  have He := shift_meet (yp J0) 7 (yp O) 36 he v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,xp_at] at Hm
  rw [yp_at,yp_at] at Hy He
  exact fun H => He (Hy (payHistory O M gb gf gs gu v get (Hm (payLeaf O J1 g1 v get (Hx H)))))
def O : Prog := ⟨151056307377098025981,2988372539940947361792⟩
def J1 : Prog := ⟨269455255540614165,5330679005611819008⟩
def J0 : Prog := ⟨4037270147944602195,79869999842655731712⟩
def M : Prog := ⟨37004048154686,732057358558752⟩
theorem paid (v : Nat) (get : Get (O.at v)) : Transfer (O.at v) :=
  paidOf O J1 J0 M (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v get
#print axioms payHistory
#print axioms paidOf
#print axioms paid
end NexoPaletteHistoricalBridge63
