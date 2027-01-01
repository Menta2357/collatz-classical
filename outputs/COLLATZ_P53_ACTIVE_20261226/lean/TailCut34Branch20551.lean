import TailCut34Branch205Zero
namespace TailCut34Branch20551
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
private theorem paid (B : Nat) (p root : Prog) (t outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (pos : 1≤B) (ba : p.a≤B*root.a) (bd : p.d≤B*root.d)
    (slack : Slack B outer (root.at t)) (get : Get outer) : Transfer (p.at t) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at t≤B*root.at t := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have lo := Nat.mul_le_mul_right (2*root.at t+1)
    (show 1 ≤ AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [wt] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  have small : 2*p.at t+1≤B*(2*root.at t+1) := by
    calc
      2*p.at t+1 ≤ 2*(B*root.at t)+1 := by omega
      _ = B*(2*root.at t)+1 := by ac_rfl
      _ ≤ B*(2*root.at t)+B := by omega
      _ = B*(2*root.at t+1) := by rw [Nat.mul_add,Nat.mul_one]
  have price : newRank (p.at t)≤B*newRank (root.at t) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi (Nat.le_trans small (Nat.mul_le_mul_left B lo))
  exact Q19Exact.payExact (p:=p) (w:=t) ok sep
    (TailBudget.payDetour B outer (root.at t) (p.at t) slack price)
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get



theorem branch (s outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (3902+4096*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (3902+4096*s)) := by
  let root : Prog := ⟨67046843135515,70368744177664⟩
  have hre : A1563Cut34.a (3902+4096*s)=root.at s := by
    change A1563Cut34.a (3902+4096*s)=67046843135515+70368744177664*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at s) := hre ▸ slack
  let p := 141746499612+148769467776*s
  let q := 3322183584+3486784401*s
  have hb : Transfer (Base0A11Cut205.b p) := by
    rw [show Base0A11Cut205.b p=Phase51RouteBooks.r2_a q by unfold Base0A11Cut205.b p Phase51RouteBooks.r2_a q; omega]
    apply TailExactPoint.restore51r2 16384 q outer (by decide) _ get
    have rb : Phase51RouteBooks.r2_a q=20411495944243+21422803359744*s := by unfold Phase51RouteBooks.r2_a q; omega
    rw [rb]
    have hi := AutoRank.upper weights522 20411495944243 21422803359744 s
    rw [show AutoRank.high weights522 20411495944243 21422803359744=1 by decide +kernel] at hi
    have hi' := Nat.mul_le_mul_right (2*(20411495944243+21422803359744*s)+1) hi
    rw [Nat.one_mul] at hi'
    have low := Nat.mul_le_mul_right (2*root.at s+1)
      (show 1 ≤ AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at low
    have sb : 2*(20411495944243+21422803359744*s)+1≤2*root.at s+1 := by
      change 2*(20411495944243+21422803359744*s)+1≤2*(67046843135515+70368744177664*s)+1
      omega
    have rank : newRank (20411495944243+21422803359744*s)≤newRank (root.at s) := by
      unfold newRank AutoRank.rank
      exact Nat.le_trans hi' (Nat.le_trans sb low)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*16384) rank) hs
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (3902+4096*s)=Base0A11Cut205.a p by unfold A1563Cut34.u Base0A11Cut205.a p; omega]
    exact Base0A11Cut205.transferViaB p hb
  · rw [show A1563Cut34.v (3902+4096*s)=644376471404539+676302730297344*s by unfold A1563Cut34.v; omega]
    exact paid 16384 ⟨644376471404539,676302730297344⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34Branch20551
