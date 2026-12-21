import Salida545875
import Phase85UnweightedChains
namespace Entrada545875Sibling
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

private theorem give {j : Nat} (ih : Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j → Transfer j) (hf : P53Flex.FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (retain : ¬R107Adaptive.Added135 j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := P53Flex.uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ih live retain
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h




private theorem retain {b d : Nat} (t : Nat)
    (h : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) :
    ¬ R107Adaptive.Added135 (b+d*t) := by
  rintro ⟨z,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq,(R107Adaptive.rowSpec z).1,Nat.add_mod,Nat.mul_mod]
  rw [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by decide)

private theorem not85 {i : Nat} (h : i%2048≠85) : ¬Joint73_1107_85.Cut85 i := by
  rintro ⟨r, hr, u, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply h
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp

private theorem paid (a d b e t : Nat) (ih : Salida545875.Restricted (a+d*t))
    (ok : GapSeven205PeriodicPay.good a d b e=true)
    (h73 : ∀ u, (b+e*u)%2048≠73) (h85 : ∀ u, (b+e*u)%2048≠85)
    (h11 : ∀ u, (b+e*u)%2048≠1107) (hnew : ∀ u, (b+e*u)%2048≠1107) :
    Transfer (b+e*t) := by
  unfold GapSeven205PeriodicPay.good at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hf,hm⟩,hr⟩,hp⟩,_⟩,_⟩,_⟩ := ok
  apply give _ (P53Flex.affineFlex b e t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (retain t hr)
  intro hl ha h51 h1569 h829
  have pn : ¬ NewlyRemoved (b+e*t) := fun h =>
    h.elim (h73 t) (fun v => v.elim (fun p => h11 t (Phase1107GuardedCandidate.cut_phase _ p)) (not85 (h85 t)))
  have pn56 : ¬ Phase1107AdaptiveNet.Cut (b+e*t) := fun h => hnew t (Phase1107AfterTriple.on1107 h)
  exact ih _ ⟨⟨hl,ha,h51,h1569,h829⟩,pn,pn56⟩ (AutoRank.sound _ ⟨a,d,b,e⟩ hp t)

private theorem paidPeriod (a d b e t : Nat) (ih : Salida545875.Restricted (a+d*t))
    (ok : GapSeven205PeriodicPay.table a d b e 9 [1]=true) (guard : t%9≠1)
    (h73 : ∀ u, (b+e*u)%2048≠73) (h85 : ∀ u, (b+e*u)%2048≠85)
    (h11 : ∀ u, (b+e*u)%2048≠1107) :
    Transfer (b+e*t) := by
  let r := t%9
  let v := t/9
  have ht : r+9*v=t := Nat.mod_add_div t 9
  have hA : (a+d*r)+(d*9)*v=a+d*t := by
    calc
      _ = a+d*(r+9*v) := by simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      _ = _ := by rw [ht]
  have hB : ∀ w, (b+e*r)+(e*9)*w=b+e*(r+9*w) := by
    intro w
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hr : r ∈ List.range 9 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hgood := List.all_eq_true.mp ok r hr
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_singleton] at hgood
  have hg := hgood.resolve_left guard
  rw [← hA] at ih
  have q := paid (a+d*r) (d*9) (b+e*r) (e*9) v ih hg
    (fun w => by rw [hB]; exact h73 _)
    (fun w => by rw [hB]; exact h85 _)
    (fun w => by rw [hB]; exact h11 _)
    (fun w => by rw [hB]; exact h11 _)
  rw [hB,ht] at q
  exact q

theorem finishSibling (t : Nat) (guard : t%9≠1) (ih : Salida545875.Restricted (12429199692883+17832200896512*t)) :
    Transfer (12429199692883+17832200896512*t) := by
  let v : Nat := 1975568+2834352*t
  have ea : Salida545875.a v = 12429199692883+17832200896512*t := by unfold Salida545875.a v; omega
  have eb : X (Salida545875.b v) = (xp ⟨109241012925,156728328192⟩).at t := by
    rw [xp_at]
    change X (Salida545875.b v) = X (109241012925+156728328192*t)
    congr 1
    unfold Salida545875.b v
    omega
  have hc : Transfer (1149553804287+1649267441664*t) := paidPeriod 12429199692883 17832200896512 1149553804287 1649267441664 t ih
    (by decide +kernel) guard (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have he : Transfer (1841362917459+2641807540224*t) := paid 12429199692883 17832200896512 1841362917459 2641807540224 t ih
    (by decide +kernel) (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  rw [←ea] at ih ⊢
  apply Salida545875.viaExit v ih
  intro hx
  rw [ea] at hx
  rw [eb]
  have h0 := shift_meet (xp ⟨12429199692883,17832200896512⟩) 0 (xp ⟨1149553804287,1649267441664⟩) 14 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨1149553804287,1649267441664⟩) 39 (xp ⟨1841362917459,2641807540224⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨1841362917459,2641807540224⟩) 12 (xp ⟨109241012925,156728328192⟩) 0 (by decide +kernel) t
  rw [yp_at] at h2
  exact h2 (he (h1 (hc (h0 hx))))
#print axioms finishSibling


end Entrada545875Sibling
