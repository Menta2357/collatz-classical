import TailH200JointOneResidue2
namespace TailH200JointTernary
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
set_option maxHeartbeats 1500000
def root0 : Prog := ⟨12526,110592⟩
def root1 : Prog := ⟨49390,110592⟩
abbrev root2 := TailH200JointOneResidue2.root2
def a : Prog := ⟨66808,589824⟩
def b : Prog := ⟨100212,884736⟩
def z : Prog := ⟨790242,1769472⟩
def i1 : Prog := ⟨111127,248832⟩
def p91 : Prog := ⟨18965794,42467328⟩
abbrev p92 := TailH200JointOneResidue2.p92

theorem case0 (w : Nat) (pa : Transfer (a.at w)) (pb : Transfer (b.at w)) :
    Transfer (root0.at w) := by
  intro hx
  have xa := shift_meet (xp root0) 4 (xp a) 8 (by decide +kernel) w (by rw [xp_at];exact hx)
  rw [xp_at] at xa
  have ya := pa xa
  have xb := shift_meet (yp a) 8 (xp b) 7 (by decide +kernel) w (by rw [yp_at];exact ya)
  rw [xp_at] at xb
  have yb := pb xb
  have h := shift_meet (yp b) 15 (yp root0) 12 (by decide +kernel) w (by rw [yp_at];exact yb)
  rwa [yp_at] at h

theorem case1 (w outer : Nat) (s : Slack 3 outer (root1.at w)) (get : Get outer)
    (pz : Transfer (z.at w)) (p9 : Transfer (p91.at w)) : Transfer (root1.at w) := by
  intro hx
  have xz := shift_meet (xp root1) 6 (xp z) 10 (by decide +kernel) w (by rw [xp_at];exact hx)
  rw [xp_at] at xz
  have yz := pz xz
  have xi := shift_meet (yp z) 11 (xp i1) 5 (by decide +kernel) w (by rw [yp_at];exact yz)
  rw [xp_at] at xi
  have s' : Slack 3 outer (root.at (1+3*w)) := by
    rw [show root.at (1+3*w)=root1.at w by dsimp [root,root1,Prog.at];omega]
    exact s
  have ti := TailH200JointFive.paidI (1+3*w) outer s' get
  rw [show TailH200JointFive.i.at (1+3*w)=i1.at w by dsimp [TailH200JointFive.i,TailH200P8Admission.p,i1,Prog.at];omega] at ti
  have yi := ti xi
  have x9 := shift_meet (yp i1) 0 (xp p91) 9 (by decide +kernel) w (by rw [yp_at];exact yi)
  rw [xp_at] at x9
  have y9 := p9 x9
  have h := shift_meet (yp p91) 17 (yp root1) 10 (by decide +kernel) w (by rw [yp_at];exact y9)
  rwa [yp_at] at h

def rows : List (Prog × Prog) := [(root0,a),(root0,b),(root1,z),(root1,p91),(root2,p92)]
theorem price (r p : Prog) (w : Nat) (hp : (r,p) ∈ rows) :
    newRank (p.at w)≤384*newRank (r.at w) := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
  have one : AutoRank.high weights522 p.a p.d=1 := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have h := AutoRank.upper weights522 p.a p.d w
  rw [one] at h
  have wi : newRank (p.at w)≤2*p.at w+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*p.at w+1) h
  have wo : 2*r.at w+1≤newRank (r.at w) := by
    have H := Nat.mul_le_mul_right (2*r.at w+1)
      (AutoRank.baseBound (fun g => decide (r.at w%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have size : 2*p.at w+1≤384*(2*r.at w+1) := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      dsimp [root0,root1,root2,TailH200JointOneResidue2.root2,a,b,z,p91,p92,TailH200JointOneResidue2.p92,Prog.at] <;> omega
  exact Nat.le_trans wi (Nat.le_trans size (Nat.mul_le_mul_left 384 wo))

private theorem smaller (B C outer j : Nat) (hc : B≤C) (s : Slack C outer j) :
    Slack B outer j := by
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank j) (Nat.mul_le_mul_left 4096 hc)) s
theorem failure (B outer v : Nat) (hb : 0<B)
    (s : Slack (B*384) outer (root.at v)) (get : Get outer) (bad : ¬Transfer (root.at v)) :
    ∃ r p w, (r,p) ∈ rows ∧ root.at v=r.at w ∧ Slack B outer (p.at w) ∧ ¬Transfer (p.at w) := by
  apply Classical.byContradiction
  intro none
  apply bad
  let w := v/3
  have pay (r p : Prog) (hp : (r,p) ∈ rows) (eq : root.at v=r.at w) : Transfer (p.at w) := by
    apply Classical.byContradiction
    intro bp
    apply none
    refine ⟨r,p,w,hp,eq,?_,bp⟩
    rw [eq] at s
    unfold Slack at *
    exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4096*B) (price r p w hp)) s
  by_cases h0 : v%3=0
  · have eq : root.at v=root0.at w := by dsimp [root,root0,Prog.at,w];omega
    rw [eq]
    exact case0 w (pay root0 a (by decide +kernel) eq) (pay root0 b (by decide +kernel) eq)
  by_cases h1 : v%3=1
  · have eq : root.at v=root1.at w := by dsimp [root,root1,Prog.at,w];omega
    rw [eq]
    have sl : Slack 3 outer (root1.at w) := by rw [←eq];exact smaller _ _ _ _ (by omega) s
    exact case1 w outer sl get (pay root1 z (by decide +kernel) eq) (pay root1 p91 (by decide +kernel) eq)
  · have eq : root.at v=root2.at w := by dsimp [root,root2,TailH200JointOneResidue2.root2,Prog.at,w];omega
    rw [eq]
    have sl : Slack 15 outer (root2.at w) := by rw [←eq];exact smaller _ _ _ _ (by omega) s
    exact TailH200JointOneResidue2.jointOne w outer sl get (pay root2 p92 (by decide +kernel) eq)
end TailH200JointTernary
