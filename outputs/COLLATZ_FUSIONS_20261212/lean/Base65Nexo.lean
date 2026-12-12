import Base65Odd
import Base0Neighbors

namespace Base65Nexo
open Nexo701 TernaryBridge

def seed (j : Nat) : Nat := 215039+663552*j
def pivot (j : Nat) : Nat := 1550035+4782969*j

private theorem run_add (a b n : Nat) : run (a+b) n = run b (run a n) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change F (run (a+b) n) = F (run b (run a n))
    rw [ih]

private theorem along {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n)) (k n : Nat) :
    C n ↔ C (run k n) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (stable _)

private theorem seedX (t : Nat) : run 2 (X (seed t)) = 1451519+4478976*t := by
  have h0 : run 0 (X (seed t)) = 645119+1990656*t := by unfold run X seed; omega
  have h1 : run 1 (X (seed t)) = 967679+2985984*t := by
    change F (run 0 (X (seed t))) = _
    rw [h0]
    unfold F
    split <;> omega
  change F (run 1 (X (seed t))) = _
  rw [h1]
  unfold F
  split <;> omega

private theorem shiftX (t : Nat) : run 10 (X (Base65Odd.shifted (seed t))) = 1451519+4478976*t := by
  have h0 : run 0 (X (Base65Odd.shifted (seed t))) = 495451808+1528823808*t := by unfold run X Base65Odd.shifted seed; omega
  have h1 : run 1 (X (Base65Odd.shifted (seed t))) = 247725904+764411904*t := by
    change F (run 0 (X (Base65Odd.shifted (seed t)))) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (X (Base65Odd.shifted (seed t))) = 123862952+382205952*t := by
    change F (run 1 (X (Base65Odd.shifted (seed t)))) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (X (Base65Odd.shifted (seed t))) = 61931476+191102976*t := by
    change F (run 2 (X (Base65Odd.shifted (seed t)))) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (X (Base65Odd.shifted (seed t))) = 30965738+95551488*t := by
    change F (run 3 (X (Base65Odd.shifted (seed t)))) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (X (Base65Odd.shifted (seed t))) = 15482869+47775744*t := by
    change F (run 4 (X (Base65Odd.shifted (seed t)))) = _
    rw [h4]
    unfold F
    split <;> omega
  have h6 : run 6 (X (Base65Odd.shifted (seed t))) = 23224304+71663616*t := by
    change F (run 5 (X (Base65Odd.shifted (seed t)))) = _
    rw [h5]
    unfold F
    split <;> omega
  have h7 : run 7 (X (Base65Odd.shifted (seed t))) = 11612152+35831808*t := by
    change F (run 6 (X (Base65Odd.shifted (seed t)))) = _
    rw [h6]
    unfold F
    split <;> omega
  have h8 : run 8 (X (Base65Odd.shifted (seed t))) = 5806076+17915904*t := by
    change F (run 7 (X (Base65Odd.shifted (seed t)))) = _
    rw [h7]
    unfold F
    split <;> omega
  have h9 : run 9 (X (Base65Odd.shifted (seed t))) = 2903038+8957952*t := by
    change F (run 8 (X (Base65Odd.shifted (seed t)))) = _
    rw [h8]
    unfold F
    split <;> omega
  change F (run 9 (X (Base65Odd.shifted (seed t)))) = _
  rw [h9]
  unfold F
  split <;> omega

private theorem seedY (t : Nat) : run 13 (Y (seed t)) = 1550035+4782969*t := by
  have h0 : run 0 (Y (seed t)) = 5806073+17915904*t := by unfold run Y seed; omega
  have h1 : run 1 (Y (seed t)) = 8709110+26873856*t := by
    change F (run 0 (Y (seed t))) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (Y (seed t)) = 4354555+13436928*t := by
    change F (run 1 (Y (seed t))) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (Y (seed t)) = 6531833+20155392*t := by
    change F (run 2 (Y (seed t))) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (Y (seed t)) = 9797750+30233088*t := by
    change F (run 3 (Y (seed t))) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (Y (seed t)) = 4898875+15116544*t := by
    change F (run 4 (Y (seed t))) = _
    rw [h4]
    unfold F
    split <;> omega
  have h6 : run 6 (Y (seed t)) = 7348313+22674816*t := by
    change F (run 5 (Y (seed t))) = _
    rw [h5]
    unfold F
    split <;> omega
  have h7 : run 7 (Y (seed t)) = 11022470+34012224*t := by
    change F (run 6 (Y (seed t))) = _
    rw [h6]
    unfold F
    split <;> omega
  have h8 : run 8 (Y (seed t)) = 5511235+17006112*t := by
    change F (run 7 (Y (seed t))) = _
    rw [h7]
    unfold F
    split <;> omega
  have h9 : run 9 (Y (seed t)) = 8266853+25509168*t := by
    change F (run 8 (Y (seed t))) = _
    rw [h8]
    unfold F
    split <;> omega
  have h10 : run 10 (Y (seed t)) = 12400280+38263752*t := by
    change F (run 9 (Y (seed t))) = _
    rw [h9]
    unfold F
    split <;> omega
  have h11 : run 11 (Y (seed t)) = 6200140+19131876*t := by
    change F (run 10 (Y (seed t))) = _
    rw [h10]
    unfold F
    split <;> omega
  have h12 : run 12 (Y (seed t)) = 3100070+9565938*t := by
    change F (run 11 (Y (seed t))) = _
    rw [h11]
    unfold F
    split <;> omega
  change F (run 12 (Y (seed t))) = _
  rw [h12]
  unfold F
  split <;> omega

private theorem shiftY (t : Nat) : run 21 (Y (Base65Odd.shifted (seed t))) = 13950317+43046721*t := by
  have h0 : run 0 (Y (Base65Odd.shifted (seed t))) = 4459066274+13759414272*t := by unfold run Y Base65Odd.shifted seed; omega
  have h1 : run 1 (Y (Base65Odd.shifted (seed t))) = 2229533137+6879707136*t := by
    change F (run 0 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (Y (Base65Odd.shifted (seed t))) = 3344299706+10319560704*t := by
    change F (run 1 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (Y (Base65Odd.shifted (seed t))) = 1672149853+5159780352*t := by
    change F (run 2 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (Y (Base65Odd.shifted (seed t))) = 2508224780+7739670528*t := by
    change F (run 3 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (Y (Base65Odd.shifted (seed t))) = 1254112390+3869835264*t := by
    change F (run 4 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h4]
    unfold F
    split <;> omega
  have h6 : run 6 (Y (Base65Odd.shifted (seed t))) = 627056195+1934917632*t := by
    change F (run 5 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h5]
    unfold F
    split <;> omega
  have h7 : run 7 (Y (Base65Odd.shifted (seed t))) = 940584293+2902376448*t := by
    change F (run 6 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h6]
    unfold F
    split <;> omega
  have h8 : run 8 (Y (Base65Odd.shifted (seed t))) = 1410876440+4353564672*t := by
    change F (run 7 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h7]
    unfold F
    split <;> omega
  have h9 : run 9 (Y (Base65Odd.shifted (seed t))) = 705438220+2176782336*t := by
    change F (run 8 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h8]
    unfold F
    split <;> omega
  have h10 : run 10 (Y (Base65Odd.shifted (seed t))) = 352719110+1088391168*t := by
    change F (run 9 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h9]
    unfold F
    split <;> omega
  have h11 : run 11 (Y (Base65Odd.shifted (seed t))) = 176359555+544195584*t := by
    change F (run 10 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h10]
    unfold F
    split <;> omega
  have h12 : run 12 (Y (Base65Odd.shifted (seed t))) = 264539333+816293376*t := by
    change F (run 11 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h11]
    unfold F
    split <;> omega
  have h13 : run 13 (Y (Base65Odd.shifted (seed t))) = 396809000+1224440064*t := by
    change F (run 12 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h12]
    unfold F
    split <;> omega
  have h14 : run 14 (Y (Base65Odd.shifted (seed t))) = 198404500+612220032*t := by
    change F (run 13 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h13]
    unfold F
    split <;> omega
  have h15 : run 15 (Y (Base65Odd.shifted (seed t))) = 99202250+306110016*t := by
    change F (run 14 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h14]
    unfold F
    split <;> omega
  have h16 : run 16 (Y (Base65Odd.shifted (seed t))) = 49601125+153055008*t := by
    change F (run 15 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h15]
    unfold F
    split <;> omega
  have h17 : run 17 (Y (Base65Odd.shifted (seed t))) = 74401688+229582512*t := by
    change F (run 16 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h16]
    unfold F
    split <;> omega
  have h18 : run 18 (Y (Base65Odd.shifted (seed t))) = 37200844+114791256*t := by
    change F (run 17 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h17]
    unfold F
    split <;> omega
  have h19 : run 19 (Y (Base65Odd.shifted (seed t))) = 18600422+57395628*t := by
    change F (run 18 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h18]
    unfold F
    split <;> omega
  have h20 : run 20 (Y (Base65Odd.shifted (seed t))) = 9300211+28697814*t := by
    change F (run 19 (Y (Base65Odd.shifted (seed t)))) = _
    rw [h19]
    unfold F
    split <;> omega
  change F (run 20 (Y (Base65Odd.shifted (seed t)))) = _
  rw [h20]
  unfold F
  split <;> omega

private theorem leftCut (t : Nat) : run 6 (64*t+2) = 2+27*t := by
  have h0 : run 0 (64*t+2) = 2+64*t := by unfold run ; omega
  have h1 : run 1 (64*t+2) = 1+32*t := by
    change F (run 0 (64*t+2)) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (64*t+2) = 2+48*t := by
    change F (run 1 (64*t+2)) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (64*t+2) = 1+24*t := by
    change F (run 2 (64*t+2)) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (64*t+2) = 2+36*t := by
    change F (run 3 (64*t+2)) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (64*t+2) = 1+18*t := by
    change F (run 4 (64*t+2)) = _
    rw [h4]
    unfold F
    split <;> omega
  change F (run 5 (64*t+2)) = _
  rw [h5]
  unfold F
  split <;> omega

private theorem rightCut (t : Nat) : run 6 (9*(64*t+2)+2) = 1+27*t := by
  have h0 : run 0 (9*(64*t+2)+2) = 20+576*t := by unfold run ; omega
  have h1 : run 1 (9*(64*t+2)+2) = 10+288*t := by
    change F (run 0 (9*(64*t+2)+2)) = _
    rw [h0]
    unfold F
    split <;> omega
  have h2 : run 2 (9*(64*t+2)+2) = 5+144*t := by
    change F (run 1 (9*(64*t+2)+2)) = _
    rw [h1]
    unfold F
    split <;> omega
  have h3 : run 3 (9*(64*t+2)+2) = 8+216*t := by
    change F (run 2 (9*(64*t+2)+2)) = _
    rw [h2]
    unfold F
    split <;> omega
  have h4 : run 4 (9*(64*t+2)+2) = 4+108*t := by
    change F (run 3 (9*(64*t+2)+2)) = _
    rw [h3]
    unfold F
    split <;> omega
  have h5 : run 5 (9*(64*t+2)+2) = 2+54*t := by
    change F (run 4 (9*(64*t+2)+2)) = _
    rw [h4]
    unfold F
    split <;> omega
  change F (run 5 (9*(64*t+2)+2)) = _
  rw [h5]
  unfold F
  split <;> omega

theorem pivot_connector (a k c : Nat)
    (reserve : 9*a=4^k*c) (phase : (3^k*c)%8=1) :
    run (9+2*k) (64*a+2) = (3^(k+2)*c+7)/8 ∧
    run (9+2*k) (9*(64*a+2)+2) = (3^(k+2)*c+7)/8 := by
  have hc : 3*4^k*c=27*a := by
    calc
      3*4^k*c = 3*(4^k*c) := by ac_rfl
      _ = 27*a := by rw [← reserve]; omega
  obtain ⟨hl,hr⟩ := Base0Neighbors.neighbors_meet k c phase
  rw [hc] at hl hr
  simp only [show 9+2*k=6+(2*k+3) by omega, run_add 6 (2*k+3), leftCut, rightCut]
  rw [Nat.add_comm 2 (27*a), Nat.add_comm 1 (27*a)]
  exact ⟨hl,hr⟩

theorem historical_meeting (j a k c : Nat)
    (entry : pivot j=64*a+2) (reserve : 9*a=4^k*c) (phase : (3^k*c)%8=1) :
    run (22+2*k) (Y (seed j)) = run (30+2*k) (Y (Base65Odd.shifted (seed j))) := by
  obtain ⟨hl,hr⟩ := pivot_connector a k c reserve phase
  have hs : run 13 (Y (seed j)) = pivot j := by rw [seedY]; rfl
  have ht : run 21 (Y (Base65Odd.shifted (seed j))) = 9*pivot j+2 := by rw [shiftY]; unfold pivot; omega
  simp only [show 22+2*k=13+(9+2*k) by omega, show 30+2*k=21+(9+2*k) by omega,
    run_add 13 (9+2*k), run_add 21 (9+2*k), hs, ht, entry, hl, hr]

theorem even_arm {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (base : ∀ w, ¬3 ∣ (w+1) → ¬8192 ∣ (w+1) → P C w) (j a k c : Nat)
    (entry : pivot j=64*a+2) (reserve : 9*a=4^k*c) (phase : (3^k*c)%8=1) :
    P C (seed j) := by
  have us : Base65Odd.shifted (seed j)=50570+62208*(seed j/81) := by
    unfold Base65Odd.shifted seed
    omega
  have ps : P C (Base65Odd.shifted (seed j)) := by rw [us]; exact Base65Odd.anchor stable base _
  have hx : run 2 (X (seed j)) = run 10 (X (Base65Odd.shifted (seed j))) := by
    rw [seedX,shiftX]
  have hy := historical_meeting j a k c entry reserve phase
  intro cx
  have cs := (along stable 2 _).mp cx
  rw [hx] at cs
  have cy := ps ((along stable 10 _).mpr cs)
  have ch := (along stable (30+2*k) _).mp cy
  rw [← hy] at ch
  exact (along stable (22+2*k) _).mpr ch

-- A complete class disjoint from the odd arm and from h = 6 modulo 32.
theorem class1486 {C : Nat → Prop} (stable : ∀ n, C n ↔ C (F n))
    (base : ∀ w, ¬3 ∣ (w+1) → ¬8192 ∣ (w+1) → P C w) (t : Nat) :
    P C (493234175+1358954496*t) := by
  have hs : 493234175+1358954496*t=seed (743+2048*t) := by unfold seed; omega
  rw [hs]
  let a := (pivot (743+2048*t)-2)/64
  apply even_arm stable base (743+2048*t) a 1 (9*(a/4))
  · dsimp [a, pivot]; omega
  · dsimp [a, pivot]; omega
  · dsimp [a, pivot]; omega

end Base65Nexo
