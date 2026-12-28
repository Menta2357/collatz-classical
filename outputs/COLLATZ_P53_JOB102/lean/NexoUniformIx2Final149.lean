import NexoUniformIx2Historical
import TailExact149
namespace NexoUniformIx2Final149
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
open NexoPaletteHistoricalBridge63 (Good payLeaf leaf leaf_at)
open NexoUniformIx2Historical (Row O J2 J J0 paidOf)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def bank : List Row := [⟨113,8⟩,⟨497,9⟩,⟨753,10⟩,⟨241,11⟩,⟨1265,12⟩,⟨3313,13⟩,⟨7409,14⟩,⟨15601,15⟩,⟨31985,16⟩,⟨130289,17⟩,⟨64753,18⟩,⟨457969,19⟩,⟨720113,20⟩,⟨1244401,21⟩,⟨195825,22⟩,⟨6487281,23⟩,⟨10681585,24⟩,⟨19070193,25⟩,⟨2292977,26⟩,⟨102956273,27⟩,⟨170065137,28⟩,⟨304282865,29⟩,⟨35847409,30⟩,⟨572718321,31⟩,⟨3793943793,32⟩,⟨1646460145,33⟩,⟨14531362033,34⟩,⟨5941427441,35⟩,⟨57481034993,36⟩,⟨23121296625,37⟩,⟨229279726833,38⟩]
def Exact (g : Row) : Prop :=
  TailExact149.checkLeaf (J2 g) ∧ Q19Exact.separate (J2 g) ∧ AvoidGate (J2 g).a (J2 g).d ∧
  AutoRank.check weights522 ⟨(O g).a,(O g).d,(J2 g).a,(J2 g).d⟩ = true ∧
  (PortNightSeparation.oldRows.all fun z => decide ((J2 g).a%Nat.gcd (J2 g).d z.2 ≠ z.1%Nat.gcd (J2 g).d z.2 ∨ z=(461188698735007,5066549580791808)))=true ∧
  (J2 g).a%Nat.gcd (J2 g).d 5066549580791808 ≠ 461188698735007%Nat.gcd (J2 g).d 5066549580791808 ∧
  (J2 g).a%Nat.gcd (J2 g).d 17179869184 ≠ 11239179347%Nat.gcd (J2 g).d 17179869184 ∧
  (Phase1107AdaptiveDirect.rows.all fun r => decide ((J2 g).a%Nat.gcd (J2 g).d r.d ≠ r.a%Nat.gcd (J2 g).d r.d))=true ∧
  (J2 g).a%Nat.gcd (J2 g).d 219122084616339456 ≠ 88448257512461395%Nat.gcd (J2 g).d 219122084616339456 ∧
  TailExact149.neq (J2 g) 167 ∧ TailExact149.neq (J2 g) 1021
instance (g : Row) : Decidable (Exact g) := by unfold Exact; infer_instance
def OK (g : Row) : Prop := Exact g ∧ Good (O g) (J g) ∧ Good (O g) (J0 g) ∧
  meet (xp (O g)) 53 (xp (J2 g)) 0 = true ∧
  meet (yp (J2 g)) 0 (xp (J g)) 4 = true ∧
  meet (yp (J g)) 8 (xp (J0 g)) 28 = true ∧
  meet (yp (J0 g)) 7 (yp (O g)) 36 = true
instance (g : Row) : Decidable (OK g) := by unfold OK; infer_instance
theorem bankOK : bank.all (fun g => decide (OK g)) = true := by decide +kernel
theorem payExact (g : Row) (h : Exact g) (v : Nat) (get : Get ((O g).at v)) : Transfer ((J2 g).at v) := by
  rcases h with ⟨hc,hs,hg,hr,ho,h415,hguard,ha,hn,h167,h1021⟩
  have n415 : ¬∃ u, (J2 g).at v=HostMulti.J415 u := by
    rintro ⟨u,eq⟩
    apply h415
    have H := congrArg (fun z : Nat => z % Nat.gcd (J2 g).d 5066549580791808) eq
    change ((J2 g).a+(J2 g).d*v)%Nat.gcd (J2 g).d 5066549580791808 =
      (461188698735007+5066549580791808*u)%Nat.gcd (J2 g).d 5066549580791808 at H
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right _ _)),
      Nat.add_zero, Nat.mod_mod, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _)),
      Nat.add_zero, Nat.mod_mod] at H
    exact H
  exact TailExact149.payExact hc hs (TailExact149.fresh _ v ho n415 hguard ha hn)
    (AutoRank.sound weights522 ⟨(O g).a,(O g).d,(J2 g).a,(J2 g).d⟩ hr v)
    ⟨TailExact149.notPhase v h167,TailExact149.notPhase v h1021⟩ hg get
theorem paid (g : Row) (h : g∈bank) (v : Nat) (get : Get ((O g).at v)) : Transfer ((O g).at v) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := of_decide_eq_true (List.all_eq_true.mp bankOK g h)
  exact paidOf g (payExact g h0) h1 h2 h3 h4 h5 h6 v get
def ex : Row := ⟨91840773361,38⟩
def T : Prog := ⟨7643474641024,22876792454961⟩
theorem payExceptional (v : Nat) (get : Get ((O ex).at v)) : Transfer ((J2 ex).at v) := by
  have pb := payLeaf (O ex) (leaf 33501 7522959753216 T) (by decide +kernel) v get
  have pc := payLeaf (O ex) (leaf 66075 14843406974976 T) (by decide +kernel) v get
  have pd := payLeaf (O ex) (leaf 47061 10567230160896 T) (by decide +kernel) v get
  have pe := payLeaf (O ex) (leaf 89343 20061226008576 T) (by decide +kernel) v get
  rw [leaf_at] at pb pc pd pe
  have e : (J2 ex).at v = No1855.v (T.at v) := by
    dsimp [J2,NexoUniformIx2Historical.lift,Prog.at,ex,T,No1855.v]
    omega
  rw [e]
  exact Joint1001.route_v (T.at v) pb pc pd pe
theorem wholeExceptional (v : Nat) (get : Get ((O ex).at v)) : Transfer ((O ex).at v) :=
  paidOf ex payExceptional (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v get
#print axioms bankOK
#print axioms paid
#print axioms wholeExceptional
end NexoUniformIx2Final149
