import TailBudget
namespace TailH200JointBypass
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def root : Prog := ⟨12526,36864⟩
def s0 : Prog := ⟨37580,110592⟩
def s1 : Prog := ⟨21140,62208⟩
def s2 : Prog := ⟨570719,1679616⟩
def s3 : Prog := ⟨15409399,45349632⟩
def s4 : Prog := ⟨5136466,15116544⟩
def s5 : Prog := ⟨190241,559872⟩
def s6 : Prog := ⟨15409520,45349632⟩
def s7 : Prog := ⟨1712168,5038848⟩
def s8 : Prog := ⟨1712167,5038848⟩
def s9 : Prog := ⟨570725,1679616⟩
def s10 : Prog := ⟨112735,331776⟩
def s11 : Prog := ⟨739654334,2176782336⟩
def s12 : Prog := ⟨246551440,725594112⟩
def s13 : Prog := ⟨82183814,241864704⟩
def s14 : Prog := ⟨9131534,26873856⟩
def s15 : Prog := ⟨27394598,80621568⟩
def s16 : Prog := ⟨3043844,8957952⟩
def s17 : Prog := ⟨82183754,241864704⟩
def s18 : Prog := ⟨246551258,725594112⟩
def s19 : Prog := ⟨539207596871,1586874322944⟩
def s20 : Prog := ⟨9131528,26873856⟩
def s21 : Prog := ⟨27394580,80621568⟩
def s22 : Prog := ⟨27394579,80621568⟩
def s23 : Prog := ⟨82183736,241864704⟩
def s24 : Prog := ⟨19970647325,58773123072⟩
def s25 : Prog := ⟨739653605,2176782336⟩
def s26 : Prog := ⟨19970647226,58773123072⟩
def s27 : Prog := ⟨1014614,2985984⟩
def s28 : Prog := ⟨3043840,8957952⟩
def s29 : Prog := ⟨27394552,80621568⟩
def s30 : Prog := ⟨1014613,2985984⟩
def s31 : Prog := ⟨338222,995328⟩
def p0 : Prog := ⟨33402,98304⟩
def p1 : Prog := ⟨4810005,14155776⟩
def p2 : Prog := ⟨136817931,402653184⟩
def p3 : Prog := ⟨68408964,201326592⟩
def p4 : Prog := ⟨6413368,18874368⟩
def p5 : Prog := ⟨307841698,905969664⟩
def p6 : Prog := ⟨102613890,301989888⟩
def p7 : Prog := ⟨51306937,150994944⟩
def p8 : Prog := ⟨153920802,452984832⟩
def p9 : Prog := ⟨4810018,14155776⟩
def leaves : List Prog := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
theorem transfer (v : Nat) (pay : ∀ p, p ∈ leaves → Transfer (p.at v)) : Transfer (root.at v) := by
  intro hx
  have h0 : Converges (s0.at v) := by
    rw [show s0 = xp root by decide +kernel, xp_at]
    exact hx
  have h1 := shift_meet s0 4 s1 0 (by decide +kernel) v h0
  have xin2 := shift_meet s1 0 (xp p0) 7 (by decide +kernel) v h1
  rw [xp_at] at xin2
  have yout2 := pay p0 (by decide +kernel) xin2
  have h2 := shift_meet (yp p0) 7 s2 0 (by decide +kernel) v (by rw [yp_at]; exact yout2)
  have xin3 := shift_meet s2 0 (xp p1) 11 (by decide +kernel) v h2
  rw [xp_at] at xin3
  have yout3 := pay p1 (by decide +kernel) xin3
  have h3 := shift_meet (yp p1) 11 s3 0 (by decide +kernel) v (by rw [yp_at]; exact yout3)
  have xin4 := shift_meet s3 0 (xp p2) 19 (by decide +kernel) v h3
  rw [xp_at] at xin4
  have yout4 := pay p2 (by decide +kernel) xin4
  have h4 := shift_meet (yp p2) 19 s4 0 (by decide +kernel) v (by rw [yp_at]; exact yout4)
  have xin5 := shift_meet s4 0 (xp p3) 18 (by decide +kernel) v h4
  rw [xp_at] at xin5
  have yout5 := pay p3 (by decide +kernel) xin5
  have h5 := shift_meet (yp p3) 18 s5 0 (by decide +kernel) v (by rw [yp_at]; exact yout5)
  have h10 := shift_meet s5 3 s10 7 (by decide +kernel) v h5
  have xin11 := shift_meet s10 0 (xp p4) 9 (by decide +kernel) v h10
  rw [xp_at] at xin11
  have yout11 := pay p4 (by decide +kernel) xin11
  have h11 := shift_meet (yp p4) 9 s11 0 (by decide +kernel) v (by rw [yp_at]; exact yout11)
  have xin12 := shift_meet s11 0 (xp p5) 13 (by decide +kernel) v h11
  rw [xp_at] at xin12
  have yout12 := pay p5 (by decide +kernel) xin12
  have h12 := shift_meet (yp p5) 13 s12 0 (by decide +kernel) v (by rw [yp_at]; exact yout12)
  have h13 := shift_meet s12 5 s13 5 (by decide +kernel) v h12
  have xin14 := shift_meet s13 0 (xp p6) 13 (by decide +kernel) v h13
  rw [xp_at] at xin14
  have yout14 := pay p6 (by decide +kernel) xin14
  have h14 := shift_meet (yp p6) 13 s14 0 (by decide +kernel) v (by rw [yp_at]; exact yout14)
  have xin15 := shift_meet s14 0 (xp p7) 12 (by decide +kernel) v h14
  rw [xp_at] at xin15
  have yout15 := pay p7 (by decide +kernel) xin15
  have h15 := shift_meet (yp p7) 12 s15 0 (by decide +kernel) v (by rw [yp_at]; exact yout15)
  have xin16 := shift_meet s15 0 (xp p8) 12 (by decide +kernel) v h15
  rw [xp_at] at xin16
  have yout16 := pay p8 (by decide +kernel) xin16
  have h16 := shift_meet (yp p8) 12 s16 0 (by decide +kernel) v (by rw [yp_at]; exact yout16)
  have h27 := shift_meet s16 2 s27 2 (by decide +kernel) v h16
  have xin28 := shift_meet s27 0 (xp p9) 7 (by decide +kernel) v h27
  rw [xp_at] at xin28
  have yout28 := pay p9 (by decide +kernel) xin28
  have h28 := shift_meet (yp p9) 7 s28 0 (by decide +kernel) v (by rw [yp_at]; exact yout28)
  have h31 := shift_meet s28 10 s31 10 (by decide +kernel) v h28
  rw [show s31 = yp root by decide +kernel, yp_at] at h31
  exact h31
private theorem sizeBound (p : Prog) (v : Nat) (hp : p ∈ leaves) : 2^36*(2*p.at v+1) ≤ 2^52*(2*root.at v+1) := by
  simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [root, Prog.at, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] <;> omega
theorem price (p : Prog) (v : Nat) (hp : p ∈ leaves) : newRank (p.at v) ≤ 2^52*newRank (root.at v) := by
  have wj : newRank (p.at v) ≤ 2^36*(2*p.at v+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ (TailSlack512.weightBound _)
  have wo : 2*root.at v+1 ≤ newRank (root.at v) := by
    have h := Nat.mul_le_mul_right (2*root.at v+1) (AutoRank.baseBound (fun g => decide (root.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using h
  exact Nat.le_trans wj (Nat.le_trans (sizeBound p v hp) (Nat.mul_le_mul_left _ wo))
theorem failure (B outer v : Nat) (s : Slack (B*2^52) outer (root.at v)) (bad : ¬Transfer (root.at v)) :
    ∃ p, p ∈ leaves ∧ Slack B outer (p.at v) ∧ ¬Transfer (p.at v) := by
  apply Classical.byContradiction
  intro h
  apply bad
  apply transfer v
  intro p hp
  apply Classical.byContradiction
  intro bp
  apply h
  refine ⟨p,hp,?_,bp⟩
  unfold Slack at s ⊢
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4096*B) (price p v hp)) s
#print axioms transfer
#print axioms price
#print axioms failure
end TailH200JointBypass
