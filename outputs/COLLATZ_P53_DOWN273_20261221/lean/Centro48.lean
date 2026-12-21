import GapSkewFast103
import Entrada545875Between
namespace Centro48
open CollatzCharacterBridge.CoberturaInverted

/-- Physical route s=0, r=3; all leaves paid from the same origin. -/
theorem route_0_3 (t : Nat)
    (ih : Salida545875.Restricted (1403180765210498131+1972098761547055104*t)) :
    Transfer (1403180765210498131+1972098761547055104*t) := by
  have hb0 : Transfer (52678693774486995+74037208411275264*t) :=
    GapSkewFast103.paid 1403180765210498131 1972098761547055104 52678693774486995 74037208411275264 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (231498166001163+325358826026112*t) :=
    GapSkewFast103.paid 1403180765210498131 1972098761547055104 231498166001163 325358826026112 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (200014415425005290+281110025686560768*t) → Converges (X (52678693774486995+74037208411275264*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨200014415425005290,281110025686560768⟩) 11 (Phase85Unweighted.xp ⟨52678693774486995,74037208411275264⟩) 17
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (52678693774486995+74037208411275264*t)) → Converges (X (231498166001163+325358826026112*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨52678693774486995,74037208411275264⟩) 15 (Phase85Unweighted.xp ⟨231498166001163,325358826026112⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (231498166001163+325358826026112*t)) → Converges (2469313770679079+3470494144278528*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨231498166001163,325358826026112⟩) 0 (⟨2469313770679079,3470494144278528⟩) 5
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (200014415425005290+281110025686560768*t) → Converges (2469313770679079+3470494144278528*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 2914+4096*t
  have hA : 178863074726995+481469424205824*v = 1403180765210498131+1972098761547055104*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 200014415425005290+281110025686560768*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 2469313770679079+3470494144278528*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=0, r=26; all leaves paid from the same origin. -/
theorem route_0_26 (t : Nat)
    (ih : Salida545875.Restricted (2498791188292195411+5916296284641165312*t)) :
    Transfer (2498791188292195411+5916296284641165312*t) := by
  have hb0 : Transfer (93810476225195475+222111625233825792*t) :=
    GapSkewFast103.paid 2498791188292195411 5916296284641165312 93810476225195475 222111625233825792 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (412253069349003+976076478078336*t) :=
    GapSkewFast103.paid 2498791188292195411 5916296284641165312 412253069349003 976076478078336 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (356186651917539050+843330077059682304*t) → Converges (X (93810476225195475+222111625233825792*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨356186651917539050,843330077059682304⟩) 11 (Phase85Unweighted.xp ⟨93810476225195475,222111625233825792⟩) 17
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (93810476225195475+222111625233825792*t)) → Converges (X (412253069349003+976076478078336*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨93810476225195475,222111625233825792⟩) 15 (Phase85Unweighted.xp ⟨412253069349003,976076478078336⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (412253069349003+976076478078336*t)) → Converges (4397366073056039+10411482432835584*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨412253069349003,976076478078336⟩) 0 (⟨4397366073056039,10411482432835584⟩) 5
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (356186651917539050+843330077059682304*t) → Converges (4397366073056039+10411482432835584*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 1729+4096*t
  have hA : 1409284936586323+1444408272617472*v = 2498791188292195411+5916296284641165312*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 356186651917539050+843330077059682304*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 4397366073056039+10411482432835584*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=0, r=60; all leaves paid from the same origin. -/
theorem route_0_60 (t : Nat)
    (ih : Salida545875.Restricted (6004744542153626707+17748888853923495936*t)) :
    Transfer (6004744542153626707+17748888853923495936*t) := by
  have hb0 : Transfer (225432180067462611+666334875701477376*t) :=
    GapSkewFast103.paid 6004744542153626707 17748888853923495936 225432180067462611 666334875701477376 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (990668760062091+2928229434235008*t) :=
    GapSkewFast103.paid 6004744542153626707 17748888853923495936 990668760062091 2928229434235008 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (855937808693647082+2529990231179046912*t) → Converges (X (225432180067462611+666334875701477376*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨855937808693647082,2529990231179046912⟩) 11 (Phase85Unweighted.xp ⟨225432180067462611,666334875701477376⟩) 17
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (225432180067462611+666334875701477376*t)) → Converges (X (990668760062091+2928229434235008*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨225432180067462611,666334875701477376⟩) 15 (Phase85Unweighted.xp ⟨990668760062091,2928229434235008⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (990668760062091+2928229434235008*t)) → Converges (10567133440662311+31234447298506752*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨990668760062091,2928229434235008⟩) 0 (⟨10567133440662311,31234447298506752⟩) 5
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (855937808693647082+2529990231179046912*t) → Converges (10567133440662311+31234447298506752*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 1385+4096*t
  have hA : 3228169428030547+4333224817852416*v = 6004744542153626707+17748888853923495936*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 855937808693647082+2529990231179046912*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 10567133440662311+31234447298506752*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Exactly the union of the three proved arithmetic progressions; the input
    remains the origin-scoped Restricted hypothesis for each progression. -/
def Selected (t i : Nat) : Prop :=
  i = 1403180765210498131+1972098761547055104*t ∨
  i = 2498791188292195411+5916296284641165312*t ∨
  i = 6004744542153626707+17748888853923495936*t

theorem allRoutes (t : Nat)
    (ih : ∀ i, Selected t i → Salida545875.Restricted i) :
    ∀ i, Selected t i → Transfer i := by
  intro i hi
  rcases hi with h0 | h1 | h2
  · rw [h0]
    exact route_0_3 t (ih _ (by simp [Selected]))
  · rw [h1]
    exact route_0_26 t (ih _ (by simp [Selected]))
  · rw [h2]
    exact route_0_60 t (ih _ (by simp [Selected]))

end Centro48
