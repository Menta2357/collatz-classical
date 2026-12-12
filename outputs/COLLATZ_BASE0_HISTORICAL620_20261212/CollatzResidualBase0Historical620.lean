import CollatzResidualBase0OrdersComplete

/-! The missing class of the historical 620 producer. The intermediate index
    i can have arbitrarily large dyadic rank. Use rank_route on the 2 mod 4
    sector. No assumption of convergence of all smaller numbers is needed. -/
namespace CollatzResidualBase0Historical620
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Regional574 Base0Variable620
open Base0Reserve15Witness (Outside)
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def t (z : Nat) := 6764 + 8192*z
def q (z : Nat) := 602 + 729*z
def i (z : Nat) := 62208*q z - 2
def c (z : Nat) := 393216*q z - 9
def U (z : Nat) := 46656*q z - 1
def K (z : Nat) := 354294*q z - 7

theorem historical (z : Nat) :
    t z % 1024 = 620 ∧ t z % 8192 = 6764 ∧
    B (t z)+1 = 8192*(3*q z) ∧ w (t z) = 498759676 + 603979776*z ∧
    i z+2 = 256*(243*q z) := by
  unfold i q w B t
  omega

theorem origX (z : Nat) : Path (X (w (t z))) 20 (U z) 9 641246 "EOOEOOEOOEOEEEOEEEEO" := by
  have p : Path 1496279030 20 28086911 9 641246 "EOOEOOEOOEOEEEOEEEEO" := by unfold Path; decide +kernel
  rw [show X (w (t z)) = 1496279030 + 2^20*(1728*z) by unfold X w t; omega,
      show U z = 28086911 + 3^9*(1728*z) by unfold U q; omega]
  exact liftPath p (1728*z)

theorem auxX (z : Nat) : Path (X (i z)) 2 (U z) 0 0 "EE" := by
  have p : Path 112347644 2 28086911 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (i z) = 112347644 + 2^2*(34012224*z) by unfold X i q; omega,
      show U z = 28086911 + 3^0*(34012224*z) by unfold U q; omega]
  exact liftPath p (34012224*z)

theorem middle (z : Nat) : Path (X (c z)) 9 (Y (i z)) 6 817 "OOOEOOOEE" := by
  have p : Path 710148071 9 1011128798 6 817 "OOOEOOOEE" := by unfold Path; decide +kernel
  rw [show X (c z) = 710148071 + 2^9*(1679616*z) by unfold X c q; omega,
      show Y (i z) = 1011128798 + 3^6*(1679616*z) by unfold Y i q; omega]
  exact liftPath p (1679616*z)

theorem origY (z : Nat) : Path (Y (w (t z))) 25 (K z) 12 174682840 "EEEOEEEEOOOEEOEOOEOOEOOEO" := by
  have p : Path 13466511272 25 213284981 12 174682840 "EEEOEEEEOOOEEOEOOEOOEOOEO" := by unfold Path; decide +kernel
  rw [show Y (w (t z)) = 13466511272 + 2^25*(486*z) by unfold Y w t; omega,
      show K z = 213284981 + 3^12*(486*z) by unfold K q; omega]
  exact liftPath p (486*z)

theorem auxY (z : Nat) : Path (Y (c z)) 16 (K z) 7 28949 "OEOEOOEEEOEEOOEE" := by
  have p : Path 6391332641 16 213284981 7 28949 "OEOEOOEEEOEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (c z) = 6391332641 + 2^16*(118098*z) by unfold Y c q; omega,
      show K z = 213284981 + 3^7*(118098*z) by unfold K q; omega]
  exact liftPath p (118098*z)

theorem aux_eligible (z : Nat) :
    0 < i z ∧ i z < w (t z) ∧ Eligible0 (i z) ∧ i z % 4 = 2 := by
  have r : i z % 4 = 2 := by unfold i q; omega
  refine ⟨by unfold i q; omega, by unfold i q w t; omega, ⟨?_,?_,?_⟩, r⟩
  · rintro ⟨m,e⟩; unfold i q at e; omega
  · rintro ⟨m,e⟩; omega
  · rintro (⟨a,k,d,e,_,_⟩ | ⟨a,k,d,e,_,_⟩) <;> omega

theorem return_eligible (z : Nat) :
    0 < c z ∧ c z < w (t z) ∧ LowRank (c z) ∧ Eligible0 (c z) ∧
    c z % 73728 ≠ 63484 := by
  have r : c z % 4 = 3 := by unfold c q; omega
  refine ⟨by unfold c q; omega, by unfold c q w t; omega,
    ⟨0,c z+2,by decide,by omega,by simp⟩, ⟨?_,?_,?_⟩, by omega⟩
  · rintro ⟨m,e⟩; unfold c q at e; omega
  · rintro ⟨m,e⟩; unfold c q at e; omega
  · rintro (⟨a,k,d,e,_,_⟩ | ⟨a,k,d,e,_,_⟩) <;> omega

private theorem dyadic (n : Nat) (pos : 0<n) :
    ∃ j d : Nat, d%2=1 ∧ n=2^j*d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases od : n%2=1
    · exact ⟨0,n,od,by simp⟩
    obtain ⟨j,z,hz,e⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨j+1,z,hz,?_⟩
    calc
      n = 2*(n/2) := by omega
      _ = 2*(2^j*z) := by rw [e]
      _ = 2^(j+1)*z := by rw [Nat.pow_succ]; ac_rfl

theorem first_transfer (base : Outside) (z : Nat) : Transfer (i z) := by
  obtain ⟨_,_,el,ph⟩ := aux_eligible z
  obtain ⟨j,d,odd,e⟩ := dyadic (i z+2) (by omega)
  exact CollatzResidualBase0WholeQ.rank_route base j (i z) d odd e el ph

theorem entry (z : Nat) (hi : Transfer (i z)) :
    Converges (X (w (t z))) → Converges (X (c z)) := by
  intro hx
  have hu : Converges (U z) := by
    simpa only [(origX z).1] using (converges_shift _ 20).mpr hx
  have hix : Converges (X (i z)) :=
    (converges_shift _ 2).mp (by rwa [(auxX z).1])
  exact (converges_shift _ 9).mp (by rw [(middle z).1]; exact hi hix)

theorem high_transfer (base : Outside) (z : Nat) : Transfer (w (t z)) := by
  intro hx
  obtain ⟨_,_,rank,el,out⟩ := return_eligible z
  have hcy := base _ rank el out (entry z (first_transfer base z) hx)
  have hk : Converges (K z) := by
    simpa only [(auxY z).1] using (converges_shift _ 16).mpr hcy
  exact (converges_shift _ 25).mp (by rwa [(origY z).1])

theorem all_orders (base : Outside) {x : Nat} (h : x%1024 = 620) : Transfer (w x) := by
  by_cases e : x%8192 = 6764
  · have eq : x = t (x/8192) := by unfold t; omega
    rw [eq]
    exact high_transfer base (x/8192)
  · exact CollatzResidualBase0OrdersComplete.full_transfer base ⟨h,e⟩

def Added (u : Nat) : Prop := ∃ x, x%1024 = 620 ∧ u = w x
def Covered0 (u : Nat) : Prop := CollatzResidualBase0OrdersComplete.Covered0 u ∨ Added u
def Remaining0 : Prop := ∀ u, LowRank u → Eligible0 u → ¬Covered0 u → Transfer u

theorem support {u : Nat} (h : Covered0 u) : u%73728=63484 := by
  rcases h with old | ⟨x,_,rfl⟩
  · exact CollatzResidualBase0OrdersComplete.support old
  · unfold w; omega

theorem outside (rest : Remaining0) : Outside := by
  intro u rk el ext
  exact rest u rk el (fun h => ext (support h))

theorem remaining_iff : CollatzResidualBase0OrdersComplete.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old u rk el free
    exact old u rk el (fun h => free (Or.inl h))
  · intro rest u rk el free
    by_cases h : Added u
    · obtain ⟨x,hx,rfl⟩ := h
      exact all_orders (outside rest) hx
    · exact rest u rk el (fun p => p.elim free h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0OrdersComplete.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)
end CollatzResidualBase0Historical620
