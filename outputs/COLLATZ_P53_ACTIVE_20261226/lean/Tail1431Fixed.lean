import TailClockScope
namespace Tail1431Fixed
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open P53Balance (newRank weights522)
open Base0Direct27 (oddPrefix)
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
private theorem cheaper (p root : Prog) (t : Nat)
    (wt : AutoRank.high weights522 p.a p.d=1) (ba : p.a<root.a) (bd : p.d≤root.d) : newRank (p.at t)<newRank (root.at t) := by
  have hi := AutoRank.upper weights522 p.a p.d t
  rw [wt] at hi
  have hi' := Nat.mul_le_mul_right (2*p.at t+1) hi
  rw [Nat.one_mul] at hi'
  have lo := Nat.mul_le_mul_right (2*root.at t+1) (show 1≤AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have sb : p.at t<root.at t := Nat.add_lt_add_of_lt_of_le ba (Nat.mul_le_mul_right t bd)
  unfold newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt hi' (Nat.lt_of_lt_of_le (by omega) lo)
def root : Prog := ⟨4611686018427284887,6917529027641081856⟩
def j0 : Prog := ⟨733007751812,1099511627776⟩
def j1 : Prog := ⟨73383542783,110075314176⟩
def j2 : Prog := ⟨549755813884,824633720832⟩
def j3 : Prog := ⟨86973087743,130459631616⟩
def j4 : Prog := ⟨366503875923,549755813888⟩
def v28 : Prog := ⟨536870911,805306368⟩
def v32 : Prog := ⟨8589934591,12884901888⟩
def v34 : Prog := ⟨34359738367,51539607552⟩
def v35 : Prog := ⟨68719476735,103079215104⟩
theorem branch (q : Nat) (ih : ∀ j, newRank j<newRank (CollatzResidualBase0Rank0A111431.a q) → Transfer j) : Transfer (CollatzResidualBase0Rank0A111431.a q) := by
  have eq : CollatzResidualBase0Rank0A111431.a q=root.at q := by rfl
  have p0 := ih (j0.at q) (by rw [eq]; exact cheaper j0 root q (by decide +kernel) (by decide) (by decide))
  have p1 := ih (j1.at q) (by rw [eq]; exact cheaper j1 root q (by decide +kernel) (by decide) (by decide))
  have p2 := ih (j2.at q) (by rw [eq]; exact cheaper j2 root q (by decide +kernel) (by decide) (by decide))
  have p3 := ih (j3.at q) (by rw [eq]; exact cheaper j3 root q (by decide +kernel) (by decide) (by decide))
  have p4 := ih (j4.at q) (by rw [eq]; exact cheaper j4 root q (by decide +kernel) (by decide) (by decide))
  obtain ⟨left,right⟩ := CollatzResidualBase0Rank0A111431.books q
  intro hx
  have hc := (converges_shift (X (CollatzResidualBase0Rank0A111431.a q)) 61).mpr hx
  rw [left.1] at hc
  have h28 := (converges_shift (2^28*(2+3*q)-1) 28).mp (by
    rw [(oddPrefix 28 (2+3*q) (by omega)).1]
    exact hc)
  have c28 : Converges (v28.at q) := by
    have e : v28.at q=2^28*(2+3*q)-1 := by unfold v28 Prog.at; simp only [Nat.reducePow]; omega
    rw [e]; exact h28
  have x0 := shift_meet v28 9 (xp j0) 21 (by decide +kernel) q
  rw [xp_at] at x0
  have a0 := p0 (x0 c28)
  have y0 := shift_meet (yp j0) 10 v32 2 (by decide +kernel) q
  rw [yp_at] at y0
  have c32 := y0 a0
  have x1 := shift_meet v32 8 (xp j1) 0 (by decide +kernel) q
  rw [xp_at] at x1
  have a1 := p1 (x1 c32)
  have y1 := shift_meet (yp j1) 0 (xp j2) 14 (by decide +kernel) q
  rw [yp_at,xp_at] at y1
  have a2 := p2 (y1 a1)
  have y2 := shift_meet (yp j2) 8 v34 4 (by decide +kernel) q
  rw [yp_at] at y2
  have c34 := y2 a2
  have x3 := shift_meet v34 5 (xp j3) 0 (by decide +kernel) q
  rw [xp_at] at x3
  have a3 := p3 (x3 c34)
  have y3 := shift_meet (yp j3) 0 (xp j4) 10 (by decide +kernel) q
  rw [yp_at,xp_at] at y3
  have a4 := p4 (y3 a3)
  have y4 := shift_meet (yp j4) 7 v35 3 (by decide +kernel) q
  rw [yp_at] at y4
  have c35 := y4 a4
  have h35 : Converges (2^35*(2+3*q)-1) := by
    have e : v35.at q=2^35*(2+3*q)-1 := by unfold v35 Prog.at; simp only [Nat.reducePow]; omega
    rw [e] at c35
    exact c35
  have hr := (converges_shift (2^35*(2+3*q)-1) 35).mpr h35
  rw [(oddPrefix 35 (2+3*q) (by omega)).1] at hr
  apply (converges_shift (Y (CollatzResidualBase0Rank0A111431.a q)) 61).mp
  rw [right.1]
  exact hr
#print axioms branch
end Tail1431Fixed
