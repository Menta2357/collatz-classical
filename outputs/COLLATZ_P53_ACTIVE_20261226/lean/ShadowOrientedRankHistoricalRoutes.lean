import ShadowOriented17Reduce
namespace ShadowOrientedRankHistoricalRoutes
open P53Balance TerrasClock CollatzCharacterBridge.CoberturaInverted
open P53Local345 (move)
set_option maxHeartbeats 1500000

theorem useDown {a j : Nat} (u : P53Local521.Use a j) : NewDown a j := by
  obtain ⟨row,hr,t,hj,ha⟩ := P53Local521.includes u.1
  apply AutoRank.contraction verified522
  exact ⟨row,List.mem_append_left _ hr,t,hj,ha⟩

/-- At the weighted-oriented minimum, every paid historical leaf is
    reversible too: its reverse rank is no greater than its forward rank. -/
theorem biUse {a j : Nat} {r : Bool} (h : ShadowOrientedRank.Minimum a r)
    (u : P53Local521.Use a j) : Converges (X j) ↔ Converges (Y j) := by
  have H := useDown u
  have down := ShadowOrientedRank.rankDown (rev:=r) H
  have lr : ShadowOrientedRank.rank j true≤ShadowOrientedRank.rank j false := by
    change 729*newRank j≤4096*newRank j
    exact Nat.mul_le_mul_right _ (by decide)
  exact ⟨ShadowOrientedRank.allLower h j H,
    ShadowOrientedRank.payReverse h (Nat.lt_of_le_of_lt lr down)⟩

/-- Reinterpret the existing physical route object in both directions;
    no recomputation of words, no new historical payment, no altered weight. -/
theorem biRoute {a lim x n : Nat} {r : Bool} (h : ShadowOrientedRank.Minimum a r)
    (route : P53Local521.Route a lim x n) : Converges x ↔ Converges (Y a) := by
  induction route with
  | finish last => exact move last
  | step cross ok _ ih => exact (move cross).trans ((biUse h ok).trans ih)

theorem excludesRoute {a lim n : Nat} (route : P53Local521.Route a lim (X a) n)
    (r : Bool) : ¬ShadowOrientedRank.Minimum a r := by
  intro h
  have H := biRoute h route
  have B := h.1
  cases r <;> simp [ShadowOrientedMinimum.Bad] at B
  · exact B.2 (H.mp B.1)
  · exact B.2 (H.mpr B.1)

theorem exclude451 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (451+576*t) r :=
  excludesRoute (P53Local521.route451 t) r

theorem exclude55 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (55+6144*t) r :=
  excludesRoute (P53Local521.route55 t) r

theorem exclude45111 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (45111+55296*t) r :=
  excludesRoute (P53Local521.route45111 t) r

theorem exclude2103 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (2103+55296*t) r :=
  excludesRoute (P53Local521.route2103 t) r

theorem exclude8247 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (8247+55296*t) r :=
  excludesRoute (P53Local521.route8247 t) r

theorem exclude14391 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (14391+55296*t) r :=
  excludesRoute (P53Local521.route14391 t) r

theorem exclude20535 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (20535+55296*t) r :=
  excludesRoute (P53Local521.route20535 t) r

theorem exclude26679 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (26679+55296*t) r :=
  excludesRoute (P53Local521.route26679 t) r

theorem exclude32823 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (32823+55296*t) r :=
  excludesRoute (P53Local521.route32823 t) r

theorem exclude38967 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (38967+55296*t) r :=
  excludesRoute (P53Local521.route38967 t) r

theorem exclude51255 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (51255+55296*t) r :=
  excludesRoute (P53Local521.route51255 t) r

theorem exclude57 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (57+6144*t) r :=
  excludesRoute (P53Local521.route57 t) r

theorem exclude4153 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (4153+6144*t) r :=
  excludesRoute (P53Local521.route4153 t) r

theorem exclude69 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (69+6144*t) r :=
  excludesRoute (P53Local521.route69 t) r

theorem exclude4165 (t : Nat) (r : Bool) : ¬ShadowOrientedRank.Minimum (4165+6144*t) r :=
  excludesRoute (P53Local521.route4165 t) r
end ShadowOrientedRankHistoricalRoutes
