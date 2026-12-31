import K2Cone10
namespace K2Admit81
open K2Period CentralBridge
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536

def rows : List (Nat × Nat × Nat × Nat) := [(824, 0, 169166849173442509011, 389405959602628655443)]

-- Both residues select r05_19 with q = 2 mod 4, so s+1 = 1 mod 4.
theorem nd (j : Nat) (hj : j%128=83) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply K2Cone108.bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega

def ok (x : Nat) : Bool :=
  K2Cone108.liveCheck (x%2048) && decide (x%3≠2 ∧ x%54≠9) &&
    K2Fine.test x && decide (x%128=83)
def both (p : Nat × Nat × Nat × Nat) : Bool := ok p.2.2.1 && ok p.2.2.2

theorem count : rows.length=1 ∧ rows.map Prod.fst=[824] := by decide +kernel
theorem book : rows.all both=true := by decide +kernel
theorem component (x : Nat) (h : ok x=true) (j : Nat) (e : j%Q=x) :
    LiveNow j ∧ ¬K17FirstTwo.Candidate j := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨live,tri⟩,fine⟩,no⟩ := h
  refine ⟨K2Cone108.admission e live tri (nd j ?_),K2Fine.fresh _ ?_⟩
  · rw [←Nat.mod_mod_of_dvd _ (by decide : 128 ∣ Q),e]
    exact no
  · unfold K2Fine.Fine
    rw [e]
    exact fine

theorem admitRows (n id x y : Nat) (mem : (n,id,x,y) ∈ rows) (j k : Nat) (e : j%Q=x) (f : k%Q=y) :
    (LiveNow j ∧ ¬K17FirstTwo.Candidate j) ∧ (LiveNow k ∧ ¬K17FirstTwo.Candidate k) := by
  have h := List.all_eq_true.mp book (n,id,x,y) mem
  simp only [both,Bool.and_eq_true] at h
  exact ⟨component x h.1 j e,component y h.2 k f⟩
end K2Admit81
