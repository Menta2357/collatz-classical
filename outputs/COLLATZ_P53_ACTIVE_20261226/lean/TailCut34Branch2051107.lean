import TailCut34Branch2051075
namespace TailCut34Branch2051107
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
    (slack : Slack 16 outer (A1563Cut34.a (1534+4096*s))) (get : Get outer)
    (ih : ∀ j, NewDown (A1563Cut34.a (1534+4096*s)) j → Transfer j) :
    Transfer (A1563Cut34.a (1534+4096*s)) := by
  let root : Prog := ⟨26364912907803,70368744177664⟩
  let b : Prog := ⟨8026437751891,21422803359744⟩
  have hre : A1563Cut34.a (1534+4096*s)=root.at s := by
    change A1563Cut34.a (1534+4096*s)=26364912907803+70368744177664*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 16 outer (root.at s) := hre ▸ slack
  let p := 55739151054+148769467776*s
  have rank : newRank (b.at s)≤newRank (root.at s) := by
    have hi := AutoRank.upper weights522 8026437751891 21422803359744 s
    rw [show AutoRank.high weights522 8026437751891 21422803359744=1 by decide +kernel] at hi
    have hi' := Nat.mul_le_mul_right (2*(8026437751891+21422803359744*s)+1) hi
    rw [Nat.one_mul] at hi'
    have low := Nat.mul_le_mul_right (2*root.at s+1)
      (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at low
    have sb : 2*(8026437751891+21422803359744*s)+1≤2*root.at s+1 := by
      change 2*(8026437751891+21422803359744*s)+1≤2*(26364912907803+70368744177664*s)+1
      omega
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi' (Nat.le_trans sb low)
  have bd : NewDown outer (b.at s) := by
    apply TailBudget.payDetour 16 outer (root.at s) (b.at s) hs
    exact Nat.le_trans rank (by omega)
  have hb : Transfer (b.at s) := by
    by_cases hit : ∃ q, b.at s=11239179347+17179869184*q
    · obtain ⟨q,eq⟩ := hit
      rw [eq]
      apply Phase1107DoubleWide.transfer
      intro j _ _ _ _ _ down
      apply ih
      rw [hre]
      rw [eq] at rank
      unfold NewDown at down ⊢
      exact Nat.lt_of_lt_of_le down (Nat.mul_le_mul_left 729 rank)
    · have fresh : TailExactPoint.PointFresh (b.at s) := by
        refine ⟨?_,?_,?_,?_⟩
        · intro hn
          obtain ⟨z,hz,q,eq⟩ := PortNightSeparation.old_in _ hn
          have all : PortNightSeparation.oldRows.all (fun z=>decide
            (b.a%Nat.gcd b.d z.2 ≠ z.1%Nat.gcd b.d z.2))=true := by decide +kernel
          have bad := TailPointFilter.pointAvoid b s z.2 z.1 (of_decide_eq_true (List.all_eq_true.mp all z hz))
          apply bad
          rw [eq,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
        · rintro ⟨q,eq,_⟩
          exact hit ⟨q,eq⟩
        · rintro ⟨r,hr,q,eq,_⟩
          have all : Phase1107AdaptiveDirect.rows.all (fun r=>decide
            (b.a%Nat.gcd b.d r.d ≠ r.a%Nat.gcd b.d r.d))=true := by decide +kernel
          have bad := TailPointFilter.pointAvoid b s r.d r.a (of_decide_eq_true (List.all_eq_true.mp all r hr))
          apply bad
          rw [eq]
          unfold Phase1107AdaptiveNet.val
          rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
        · rintro ⟨q,_,_,eq⟩
          have bad := TailPointFilter.pointAvoid b s 219122084616339456 88448257512461395 (by decide)
          apply bad
          unfold NineCRT.origin NineCRT.idx at eq
          rw [show b.at s=88448257512461395+219122084616339456*q by omega,
              Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
      exact TailExactPoint.payExact (p:=b) (w:=s) (by decide +kernel) (by decide +kernel) fresh bd
        ⟨Q19Exact.notPhase s (by decide),Q19Exact.notPhase s (by decide)⟩ (by decide +kernel) get
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (1534+4096*s)=Base0A11Cut205.a p by unfold A1563Cut34.u Base0A11Cut205.a p; omega]
    apply Base0A11Cut205.transferViaB
    rw [show Base0A11Cut205.b p=b.at s by
      change Base0A11Cut205.b p=8026437751891+21422803359744*s
      unfold Base0A11Cut205.b p
      omega]
    exact hb
  · rw [show A1563Cut34.v (1534+4096*s)=253388955451387+676302730297344*s by unfold A1563Cut34.v; omega]
    exact paid 16 ⟨253388955451387,676302730297344⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34Branch2051107
