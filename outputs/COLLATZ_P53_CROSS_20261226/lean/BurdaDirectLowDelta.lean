import Nine1175Odd1Delta
import ShadowBurdaDirectLowV2

namespace BurdaDirectLowDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
set_option maxRecDepth 8192

def Added := ShadowBurdaDirectLowV2.Guard
def Updated (i : Nat) := Nine1175Odd1Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

theorem fresh (i : Nat) (g : Added i) :
    LiveNow i ∧ ¬Nine1175Odd1Delta.Updated i := by
  obtain ⟨live, old, p1037, p1663, p471, p1175, offBank, offOdd, offEven, noDirect, noCheap, noLow, _⟩ := ShadowBurdaDirectLowV2.net i g
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high) | table) | reverse) | prevEven) | odd1)
  · exact old h
  · obtain ⟨t, rfl⟩ := original1037
    exact p1037 (by omega)
  · obtain ⟨t, rfl⟩ := original471
    exact p471 (by unfold Forward471Delta.a; omega)
  · rcases dyadic with ⟨v, _, _, rfl⟩ | ⟨v, _, rfl⟩
    · exact p1037 (by omega)
    · exact p1663 (by omega)
  · rcases complement with ⟨v, _, _, rfl⟩ | ⟨v, _, _, rfl⟩
    · exact p1037 (by omega)
    · exact p1663 (by omega)
  · obtain ⟨v, _, _, _, rfl⟩ := wide471
    exact p471 (by unfold ForwardDyadic471Delta.a; omega)
  · obtain ⟨u, _, eq⟩ := three
    exact off u eq
  · obtain ⟨u, _, eq⟩ := neighbor
    exact off u eq
  · obtain ⟨t, _, eq⟩ := t24
    exact off _ eq
  · obtain ⟨v, _, eq⟩ := v146
    exact off _ eq
  · exact off 19 point
  · obtain ⟨v, _, eq⟩ := v80
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := selector
    exact off _ eq
  · exact offBank bank
  · obtain ⟨w, _, eq⟩ := adaptive
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := minus
    exact off _ eq
  · exact offOdd adjacent
  · obtain ⟨k, _, _, eq⟩ := inverseNine
    exact off _ eq
  · exact offEven even
  · obtain ⟨t, eq⟩ := h8
    exact off _ eq

  · exact noDirect rational
  · obtain ⟨h3,h54,e,em,t,q,u,z,r,hq,E,R⟩ := historical.1
    exact noCheap ⟨h3,h54,e,em,t,q,u,z,r,by omega,E,R⟩
  · exact noCheap cheap.1
  · exact noLow low.1
  · obtain ⟨k, _, _, _, _, _, eq⟩ := high
    exact off _ eq

  · obtain ⟨k,_,eq⟩ := table
    exact off _ eq
  · obtain ⟨k,_,eq⟩ := reverse
    exact off _ eq
  · obtain ⟨k,_,_,_,eq⟩ := prevEven
    exact off _ eq
  · obtain ⟨n,eq⟩ := odd1
    exact off _ eq

theorem paid (i : Nat) (added : Added i) : Transfer i :=
  (ShadowBurdaDirectLowV2.net i added).2.2.2.2.2.2.2.2.2.2.2.2

theorem restore (rem : RemainingCandidateLocal) : Nine1175Odd1Delta.RemainingCandidateLocal := by
  intro i l o
  by_cases h : Added i
  · exact paid i h
  · exact rem i l (fun hit => hit.elim o h)

theorem after_active : Nine1175Odd1Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Nine1175Odd1Delta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Nine1175Odd1Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1,(fresh i hit).2,.inr hit⟩

theorem witness : LiveNow 113497 ∧ ¬Nine1175Odd1Delta.Updated 113497 ∧ Updated 113497 := by
  apply (exact_delta_after_active _).mpr
  let e : ShadowBurdaRational13.Row := ⟨857,⟨7001,8192⟩,⟨208,243⟩,13⟩
  have em : e ∈ ShadowBurdaRational13.entries := by
    simp [e,ShadowBurdaRational13.entries]
  refine ⟨by decide, by decide, e, em, 13, 0, 43767, 3367, ?_, by decide, ?_, ?_, .inr (by decide)⟩
  · change 113497 = 7001+8192*13
    omega
  · change 13*(208+243*13) = 4+16^0*43767
    omega
  · change 13*3367 = 4+3^0*43767
    omega
end BurdaDirectLowDelta
