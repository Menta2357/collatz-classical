import TailH200P6P8Common
namespace TailH200CommonCenter
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
open Base0Variable620 (Path)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def t : Prog := ⟨75156,221184⟩
def l0 : Prog := ⟨3607537,10616832⟩
def l1 : Prog := ⟨28860301,84934656⟩
def l2 : Prog := ⟨259742715,764411904⟩
def l3 : Prog := ⟨57720597,169869312⟩
def l4 : Prog := ⟨10822611,31850496⟩
def l5 : Prog := ⟨300627,884736⟩
private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm
private theorem transport {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v)
    (hx : Converges x) : Converges y :=
  (pathConv right).mpr ((pathConv left).mp hx)

theorem tTransfer (v : Nat)
    (a0 : Transfer (l0.at v)) (a1 : Transfer (l1.at v))
    (a2 : Transfer (l2.at v)) (a3 : Transfer (l3.at v))
    (a4 : Transfer (l4.at v)) (a5 : Transfer (l5.at v)) : Transfer (t.at v) := by
  let j := 782+2304*v
  rw [show t.at v=84+96*j by dsimp [t,Prog.at,j];omega]
  have p0 : Transfer (4081+4608*j) := by
    rw [show 4081+4608*j=l0.at v by dsimp [j,l0,Prog.at];omega]
    exact a0
  have p1 : Transfer (32653+36864*j) := by
    rw [show 32653+36864*j=l1.at v by dsimp [j,l1,Prog.at];omega]
    exact a1
  have p2 : Transfer (293883+331776*j) := by
    rw [show 293883+331776*j=l2.at v by dsimp [j,l2,Prog.at];omega]
    exact a2
  have p3 : Transfer (65301+73728*j) := by
    rw [show 65301+73728*j=l3.at v by dsimp [j,l3,Prog.at];omega]
    exact a3
  have p4 : Transfer (12243+13824*j) := by
    rw [show 12243+13824*j=l4.at v by dsimp [j,l4,Prog.at];omega]
    exact a4
  have p5 : Transfer (339+384*j) := by
    rw [show 339+384*j=l5.at v by dsimp [j,l5,Prog.at];omega]
    exact a5
  intro hx
  have h0 := p0 (transport (Base0Rank1_128.r84_96L0 j) (Base0Rank1_128.r84_96R0 j) hx)
  have h1 := p1 (transport (Base0Rank1_128.r84_96L1 j) (Base0Rank1_128.r84_96R1 j) h0)
  have h2 := p2 (transport (Base0Rank1_128.r84_96L2 j) (Base0Rank1_128.r84_96R2 j) h1)
  have h3 := p3 (transport (Base0Rank1_128.r84_96L3 j) (Base0Rank1_128.r84_96R3 j) h2)
  have h4 := p4 (transport (Base0Rank1_128.r84_96L4 j) (Base0Rank1_128.r84_96R4 j) h3)
  have h5 := p5 (transport (Base0Rank1_128.r84_96L5 j) (Base0Rank1_128.r84_96R5 j) h4)
  exact transport (Base0Rank1_128.r84_96L6 j) (Base0Rank1_128.r84_96R6 j) h5
private theorem pay (p : Prog) (v outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (off : Q19Exact.neq p 167 ∧ Q19Exact.neq p 1021)
    (gate : JointGate92V7Last22Guard.AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (size : 2*p.at v+1≤24576*(2*root.at v+1))
    (s : Slack 24576 outer (root.at v)) (get : Get outer) :
    Transfer (p.at v) := by
  have H := AutoRank.upper weights522 p.a p.d v
  rw [wt] at H
  have wi : newRank (p.at v)≤2*p.at v+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*p.at v+1) H
  have wr : 2*root.at v+1≤newRank (root.at v) := by
    have H := Nat.mul_le_mul_right (2*root.at v+1)
      (AutoRank.baseBound (fun g => decide (root.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have price := Nat.le_trans wi (Nat.le_trans size (Nat.mul_le_mul_left 24576 wr))
  exact Q19Exact.payExact ok sep (TailBudget.payDetour 24576 outer (root.at v) (p.at v) s price)
    ⟨Q19Exact.notPhase v off.1,Q19Exact.notPhase v off.2⟩ gate get

theorem paidT (v outer : Nat) (s : Slack 24576 outer (root.at v)) (get : Get outer)
    (last : Transfer (l5.at v)) : Transfer (t.at v) := by
  apply tTransfer v _ _ _ _ _ last
  · exact pay l0 v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [l0,root,Prog.at];omega) s get
  · exact pay l1 v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [l1,root,Prog.at];omega) s get
  · exact pay l2 v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [l2,root,Prog.at];omega) s get
  · exact pay l3 v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [l3,root,Prog.at];omega) s get
  · exact pay l4 v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [l4,root,Prog.at];omega) s get
theorem bridge (v outer : Nat) (s : Slack 24576 outer (root.at v)) (get : Get outer)
    (last : Transfer (l5.at v)) (center : Converges (s10.at v)) :
    Transfer (p6.at v) ∧ Transfer (p8.at v) := by
  have xin := shift_meet s10 0 (xp t) 1 (by decide +kernel) v center
  rw [xp_at] at xin
  have yout := paidT v outer s get last xin
  let N : Prog := ⟨126827,373248⟩
  have y := shift_meet (yp t) 4 N 0 (by decide +kernel) v
  rw [yp_at] at y
  have n := y yout
  have h := shift_meet N 0 ⟨56367,165888⟩ 2 (by decide +kernel) v n
  have hm : Converges (TailH200P6P8Common.m v) := h
  have sp : Slack 1 outer (p6.at v) := by
    unfold Slack at *
    have le := Nat.mul_le_mul_left 4096 (TailH200JointPrice.price p6 v (by decide +kernel))
    exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc,Nat.mul_one] using le) s
  exact TailH200P6P8Common.both 1 outer v (by decide) sp get hm

theorem jointCompressed (v outer : Nat) (s : Slack 24576 outer (root.at v))
    (get : Get outer) (last : Transfer (l5.at v))
    (pay : ∀ p, p ∈ leaves → p≠p6 → p≠p8 → Transfer (p.at v)) :
    Transfer (root.at v) := by
  intro hx
  have h0 : Converges (s0.at v) := by
    rw [show s0=xp root by decide +kernel,xp_at]
    exact hx
  have h1 := shift_meet s0 4 s1 0 (by decide +kernel) v h0
  have a0 := shift_meet s1 0 (xp p0) 7 (by decide +kernel) v h1
  rw [xp_at] at a0
  have b0 := pay p0 (by decide +kernel) (by decide +kernel) (by decide +kernel) a0
  have h2 := shift_meet (yp p0) 7 s2 0 (by decide +kernel) v (by rw [yp_at]; exact b0)
  have a1 := shift_meet s2 0 (xp p1) 11 (by decide +kernel) v h2
  rw [xp_at] at a1
  have b1 := pay p1 (by decide +kernel) (by decide +kernel) (by decide +kernel) a1
  have h3 := shift_meet (yp p1) 11 s3 0 (by decide +kernel) v (by rw [yp_at]; exact b1)
  have a2 := shift_meet s3 0 (xp p2) 19 (by decide +kernel) v h3
  rw [xp_at] at a2
  have b2 := pay p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) a2
  have h4 := shift_meet (yp p2) 19 s4 0 (by decide +kernel) v (by rw [yp_at]; exact b2)
  have a3 := shift_meet s4 0 (xp p3) 18 (by decide +kernel) v h4
  rw [xp_at] at a3
  have b3 := pay p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) a3
  have h5 := shift_meet (yp p3) 18 s5 0 (by decide +kernel) v (by rw [yp_at]; exact b3)
  have center := shift_meet s5 3 s10 7 (by decide +kernel) v h5
  obtain ⟨g6,g8⟩ := bridge v outer s get last center
  apply TailH200JointBypass.transfer v _ hx
  intro p hp
  by_cases e6 : p=p6
  · subst p
    exact g6
  by_cases e8 : p=p8
  · subst p
    exact g8
  exact pay p hp e6 e8
end TailH200CommonCenter
