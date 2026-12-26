import TailPointFilter
namespace TailCut34Branch2051075
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open PortNightSeparation (oldRows)
open GapSeven205Compose (masks)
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



set_option maxHeartbeats 6000000 in
private theorem hitGuard (s : Nat)
    (h : (196426908853525+433811768034816*s)%844424930131968=76864783122709%844424930131968) :
    s%549755813888=388392710106 := by
  have e := Nat.mod_add_div (196426908853525+433811768034816*s) 844424930131968
  rw [h] at e
  rw [show 76864783122709%844424930131968=76864783122709 by decide] at e
  generalize hk : (196426908853525+433811768034816*s)/844424930131968=k at e
  have ebig : 76864783122709+1536*(549755813888*k)=76864783122709+1536*(282429536481*s+77839925606) := by
    calc
      _ = 76864783122709+844424930131968*k := by rw [←Nat.mul_assoc]
      _ = 196426908853525+433811768034816*s := e
      _ = _ := by
        rw [Nat.mul_add,←Nat.mul_assoc]
        rw [show 1536*282429536481=433811768034816 by decide,
            show 1536*77839925606=119562125730816 by decide]
        calc
          _ = (76864783122709+119562125730816)+433811768034816*s := by rfl
          _ = _ := by ac_rfl
  have eq : 282429536481*s+77839925606=549755813888*k :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0<1536) (Nat.add_left_cancel ebig).symm
  have scaled : s+161363103782+549755813888*(129468414403*s+35682570141)=549755813888*(252013349665*k) := by
    calc
      _ = (1+549755813888*129468414403)*s+(549755813888*35682570141+161363103782) := by
        rw [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
        ac_rfl
      _ = 252013349665*(282429536481*s+77839925606) := by
        rw [Nat.mul_add, ←Nat.mul_assoc]
      _ = _ := by rw [eq]; ac_rfl
  have md := congrArg (fun x : Nat=> x%549755813888) scaled
  have m0 : (549755813888*(129468414403*s+35682570141))%549755813888=0 := Nat.mul_mod_right _ _
  have m1 : (549755813888*(252013349665*k))%549755813888=0 := Nat.mul_mod_right _ _
  change (s+161363103782+549755813888*(129468414403*s+35682570141))%549755813888=(549755813888*(252013349665*k))%549755813888 at md
  rw [Nat.add_mod,m0,m1,Nat.add_zero,Nat.mod_mod] at md
  have em := Nat.add_mod s 161363103782 549755813888
  rw [show 161363103782%549755813888=161363103782 by decide] at em
  have em0 : (s%549755813888+161363103782)%549755813888=0 := em.symm.trans md
  have hslt : s%549755813888<549755813888 := Nat.mod_lt _ (by decide)
  clear h e ebig eq scaled md m0 m1 hk em
  generalize hsrem : s%549755813888=x at em0 hslt ⊢
  omega

private theorem second (s outer : Nat)
    (slack : Slack 16 outer (A1563Cut34.a (1854+4096*s))) (get : Get outer)
    (ih : ∀ j, NewDown (A1563Cut34.a (1854+4096*s)) j → Transfer j) :
    Transfer (196426908853525+433811768034816*s) := by
  by_cases hit : s%549755813888=388392710106
  · let m := s/549755813888
    have es : s=388392710106+549755813888*m := by unfold m; omega
    let z := 199531447084+282429536481*m
    rw [show 196426908853525+433811768034816*s=Ports45.target .p20 z by
      change 196426908853525+433811768034816*s=76864783122709+844424930131968*z
      unfold z
      omega]
    apply Ports45.bridge20
    apply ih
    rw [show A1563Cut34.a (1854+4096*s)=27330707257950591783319067+38685626227668133590597632*m by unfold A1563Cut34.a; omega,
        show Ports45.F1021 z=2961726473375051394935805+4192216551741314046099456*m by unfold Ports45.F1021 z; omega]
    exact AutoRank.sound weights522 ⟨27330707257950591783319067,38685626227668133590597632,2961726473375051394935805,4192216551741314046099456⟩ (by decide +kernel) m
  · let root : Prog := ⟨31862471046683,70368744177664⟩
    let p : Prog := ⟨196426908853525,433811768034816⟩
    have hre : A1563Cut34.a (1854+4096*s)=root.at s := by
      change A1563Cut34.a (1854+4096*s)=31862471046683+70368744177664*s
      unfold A1563Cut34.a
      omega
    have hs : Slack 16 outer (root.at s) := hre ▸ slack
    have down : NewDown outer (p.at s) := by
      apply TailBudget.payDetour 16 outer (root.at s) (p.at s) hs
      have hi := AutoRank.upper weights522 196426908853525 433811768034816 s
      rw [show AutoRank.high weights522 196426908853525 433811768034816=1 by decide +kernel] at hi
      have hi' := Nat.mul_le_mul_right (2*(196426908853525+433811768034816*s)+1) hi
      rw [Nat.one_mul] at hi'
      have low := Nat.mul_le_mul_right (2*root.at s+1)
        (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
      rw [Nat.one_mul] at low
      have sb : 2*(196426908853525+433811768034816*s)+1≤16*(2*root.at s+1) := by
        change 2*(196426908853525+433811768034816*s)+1≤16*(2*(31862471046683+70368744177664*s)+1)
        omega
      unfold newRank AutoRank.rank
      exact Nat.le_trans hi' (Nat.le_trans sb (Nat.mul_le_mul_left 16 low))
    have no : (p.at s)%844424930131968≠76864783122709%844424930131968 := fun eq=>hit (hitGuard s eq)
    have hm := TailPointFilter.maskPoint p s masks [] (by decide +kernel) (by simp)
    have hc := TailPointFilter.rowPoint p s oldRows [(76864783122709,844424930131968)]
      (by decide +kernel) (fun z hz => by
        simp only [List.mem_singleton] at hz
        subst z
        exact no)
    have off : Q19Exact.off ⟨p.at s,0⟩ := by
      simp only [Q19Exact.off,Q19Exact.neq,Nat.gcd_zero_left]
      exact ⟨TailPointFilter.pointAvoid p s 2048 73 (by decide),
        TailPointFilter.pointAvoid p s 2048 85 (by decide),
        TailPointFilter.pointAvoid p s 2048 1107 (by decide),
        TailPointFilter.pointAvoid p s 2048 167 (by decide),
        TailPointFilter.pointAvoid p s 2048 1793 (by decide),
        TailPointFilter.pointAvoid p s 2048 149 (by decide)⟩
    exact TailPointFilter.atom p s outer (by decide +kernel) hm (by decide +kernel) off hc
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) down get

theorem branch (s outer : Nat)
    (slack : Slack 16 outer (A1563Cut34.a (1854+4096*s))) (get : Get outer)
    (ih : ∀ j, NewDown (A1563Cut34.a (1854+4096*s)) j → Transfer j) :
    Transfer (A1563Cut34.a (1854+4096*s)) := by
  let root : Prog := ⟨31862471046683,70368744177664⟩
  have hre : A1563Cut34.a (1854+4096*s)=root.at s := by
    change A1563Cut34.a (1854+4096*s)=31862471046683+70368744177664*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 16 outer (root.at s) := hre ▸ slack
  let p := 67361765724+148769467776*s
  let z := 175421264+387420489*s
  have hb : Transfer (Base0A11Cut205.b p) := by
    rw [show Base0A11Cut205.b p=50227+55296*z by unfold Base0A11Cut205.b p z; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Pair.row24mod27P00 z) (P53Pair.row24mod27P01 z)).mp hx
    have hp0 : Transfer (1428697+1572864*z) := by
      rw [show 1428697+1572864*z=275913792408793+609359740010496*s by unfold z; omega]
      exact paid 16 ⟨275913792408793,609359740010496⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Pair.row24mod27P02 z) (P53Pair.row24mod27P03 z)).mp y0
    have hp1 : Transfer (1017109+1119744*z) := by
      rw [show 1017109+1119744*z=196426908853525+433811768034816*s by unfold z; omega]
      exact second s outer slack get ih
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Pair.row24mod27P04 z) (P53Pair.row24mod27P05 z)).mp y1
    have hp2 : Transfer (1607283+1769472*z) := by
      rw [show 1607283+1769472*z=310403016459891+685529707511808*s by unfold z; omega]
      exact paid 16 ⟨310403016459891,685529707511808⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    exact (P53Three.meeting (P53Pair.row24mod27P06 z) (P53Pair.row24mod27P07 z)).mp y2
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (1854+4096*s)=Base0A11Cut205.a p by unfold A1563Cut34.u Base0A11Cut205.a p; omega]
    exact Base0A11Cut205.transferViaB p hb
  · rw [show A1563Cut34.v (1854+4096*s)=306225106255867+676302730297344*s by unfold A1563Cut34.v; omega]
    exact paid 16 ⟨306225106255867,676302730297344⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34Branch2051075
