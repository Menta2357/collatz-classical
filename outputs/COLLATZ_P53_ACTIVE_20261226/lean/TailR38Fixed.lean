import TailAll34Scope
import NexoRegionBridge
namespace TailR38Fixed
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open A1563History (seed w)
open P53Balance (newRank weights522)
open Base0Direct27 (oddPrefix)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option maxRecDepth 32768
def j0 : Prog := ⟨286654463,429981696⟩
def j1 : Prog := ⟨2147483644,3221225472⟩
def j2 : Prog := ⟨183251937924,274877906944⟩
def j3 : Prog := ⟨2932031007364,4398046511104⟩
def j4 : Prog := ⟨46912496118404,70368744177664⟩
private theorem seedMargin (t : Nat) : 145*(w t+1)<seed t := by
  unfold w seed
  omega
private theorem wResidue (t : Nat) : (w t+1)%3=2 := by
  have eq : w t+1=2+3*(3109267288066392+8105110306037952534*t) := by unfold w; omega
  rw [eq,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
private theorem dResidue (t d : Nat) (eq : w t+1=2^38*d) : d%3=2 := by
  have g := congrArg (fun x : Nat=>x%3) eq
  change (w t+1)%3=(2^38*d)%3 at g
  rw [wResidue,Nat.mul_mod,show (2^38:Nat)%3=1 by decide,Nat.one_mul,Nat.mod_mod] at g
  exact g.symm
private theorem price (p : Prog) (t q : Nat)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤145*2^38*2) (bd : p.d≤145*2^38*3)
    (eq : w t+1=2^38*(2+3*q)) : newRank (p.at q)<newRank (seed t) := by
  have jbound := Nat.add_le_add ba (Nat.mul_le_mul_right q bd)
  have jb : p.at q≤145*2^38*(2+3*q) := by
    change p.a+p.d*q≤145*2^38*(2+3*q)
    omega
  have hi := AutoRank.upper weights522 p.a p.d q
  rw [wt] at hi
  have hi' := Nat.mul_le_mul_right (2*p.at q+1) hi
  rw [Nat.one_mul] at hi'
  have lo := Nat.mul_le_mul_right (2*seed t+1) (show 1≤AutoRank.wt weights522 (seed t) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have small : 2*p.at q+1<2*seed t+1 := by
    rw [Nat.mul_assoc,←eq] at jb
    have hb := Nat.lt_of_le_of_lt jb (seedMargin t)
    omega
  unfold newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt hi' (Nat.lt_of_lt_of_le small lo)
theorem chain (q : Nat) (h0 : Transfer (j0.at q)) (h1 : Transfer (j1.at q)) (h2 : Transfer (j2.at q)) (h3 : Transfer (j3.at q)) (h4 : Transfer (j4.at q)) : Converges ((⟨33554431,50331648⟩ : Prog).at q) → Converges ((⟨549755813887,824633720832⟩ : Prog).at q) := by
  intro hc
  have x0 := shift_meet ⟨33554431,50331648⟩ 8 (xp j0) 0 (by decide +kernel) q
  rw [xp_at] at x0
  have y0 := h0 (x0 hc)
  have x1 := shift_meet (yp j0) 0 (xp j1) 14 (by decide +kernel) q
  rw [yp_at,xp_at] at x1
  have y1 := h1 (x1 y0)
  have x2 := shift_meet (yp j1) 8 ⟨134217727,201326592⟩ 4 (by decide +kernel) q
  rw [yp_at] at x2
  have c26 := x2 y1
  have x3 := shift_meet ⟨134217727,201326592⟩ 9 (xp j2) 21 (by decide +kernel) q
  rw [xp_at] at x3
  have y3 := h2 (x3 c26)
  have z3 := shift_meet (yp j2) 10 ⟨2147483647,3221225472⟩ 2 (by decide +kernel) q
  rw [yp_at] at z3
  have c30 := z3 y3
  have x4 := shift_meet ⟨2147483647,3221225472⟩ 9 (xp j3) 21 (by decide +kernel) q
  rw [xp_at] at x4
  have y4 := h3 (x4 c30)
  have z4 := shift_meet (yp j3) 10 ⟨34359738367,51539607552⟩ 2 (by decide +kernel) q
  rw [yp_at] at z4
  have c34 := z4 y4
  have x5 := shift_meet ⟨34359738367,51539607552⟩ 9 (xp j4) 21 (by decide +kernel) q
  rw [xp_at] at x5
  have y5 := h4 (x5 c34)
  have z5 := shift_meet (yp j4) 10 ⟨549755813887,824633720832⟩ 2 (by decide +kernel) q
  rw [yp_at] at z5
  have c38 := z5 y5
  exact c38
theorem branch (t : Nat) (hit : 2^38 ∣ w t+1)
    (ih : ∀ j, newRank j<newRank (seed t) → Transfer j) : Transfer (seed t) := by
  obtain ⟨d,hdEq⟩ := hit
  have hd : 0<d := by omega
  have dm : d%3=2 := dResidue t d hdEq
  let q := d/3
  have dq : d=2+3*q := by unfold q; omega
  have eq : w t+1=2^38*(2+3*q) := by rw [←dq]; exact hdEq
  have ⟨left,right⟩ := A1563R38.books t 38 d (by decide) hd hdEq
  intro hx
  have hleft := (converges_shift (X (seed t)) (69+38)).mpr hx
  rw [left.1] at hleft
  have h24 := (converges_shift (2^24*d-1) 24).mp (by
    rw [(oddPrefix 24 d hd).1]
    exact hleft)
  have c24 : Converges ((⟨33554431,50331648⟩ : Prog).at q) := by
    rw [dq] at h24
    change Converges (33554431+50331648*q)
    rw [show 33554431+50331648*q=2^24*(2+3*q)-1 by simp only [Nat.reducePow]; omega]
    exact h24
  have p0 := ih _ (price j0 t q (by decide +kernel) (by decide) (by decide) eq)
  have p1 := ih _ (price j1 t q (by decide +kernel) (by decide) (by decide) eq)
  have p2 := ih _ (price j2 t q (by decide +kernel) (by decide) (by decide) eq)
  have p3 := ih _ (price j3 t q (by decide +kernel) (by decide) (by decide) eq)
  have p4 := ih _ (price j4 t q (by decide +kernel) (by decide) (by decide) eq)
  have c38 := chain q p0 p1 p2 p3 p4 c24
  have hw : Converges (2^38*d-1) := by
    rw [dq]
    change Converges (2^38*(2+3*q)-1)
    rw [show 2^38*(2+3*q)-1=549755813887+824633720832*q by simp only [Nat.reducePow]; omega]
    exact c38
  have hright := (converges_shift (2^38*d-1) 38).mpr hw
  rw [(oddPrefix 38 d hd).1] at hright
  apply (converges_shift (Y (seed t)) (69+38)).mp
  rw [right.1]
  exact hright
#print axioms chain
#print axioms branch
end TailR38Fixed
