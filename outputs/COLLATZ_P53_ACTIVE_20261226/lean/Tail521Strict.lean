import TailFlattenBudget
namespace Tail521Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
open P53Local521
open P53Local345 (Meet move)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem checked : P53Local521.extra.all (AutoRank.check weights522) = true := by decide +kernel

theorem runRoute {a lim x n : Nat} (ih : ∀ j, NewDown a j → Transfer j)
    (route : P53Local521.Route a lim x n) : Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur =>
    exact fun hx => recur (ih _ (AutoRank.contraction checked ok.1) ((move cross).mp hx))

theorem dispatch (i : Nat) (ih : ∀ j, NewDown i j → Transfer j) (s : Nat × Nat)
    (m : s ∈ blocks) (active : i%s.1 = s.2) : Transfer i := by
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change i%6144=55 at active
    have form : i=55+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route55 _)
  · change i%55296=45111 at active
    have form : i=45111+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route45111 _)
  · change i%55296=2103 at active
    have form : i=2103+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route2103 _)
  · change i%55296=8247 at active
    have form : i=8247+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route8247 _)
  · change i%55296=14391 at active
    have form : i=14391+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route14391 _)
  · change i%55296=20535 at active
    have form : i=20535+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route20535 _)
  · change i%55296=26679 at active
    have form : i=26679+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route26679 _)
  · change i%55296=32823 at active
    have form : i=32823+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route32823 _)
  · change i%55296=38967 at active
    have form : i=38967+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route38967 _)
  · change i%55296=51255 at active
    have form : i=51255+55296*(i/55296) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route51255 _)
  · change i%6144=57 at active
    have form : i=57+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route57 _)
  · change i%6144=4153 at active
    have form : i=4153+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route4153 _)
  · change i%6144=69 at active
    have form : i=69+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route69 _)
  · change i%6144=4165 at active
    have form : i=4165+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route4165 _)

theorem phase (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have h := multiplicity i p
  rw [if_neg (P53Local322.needTernary need)] at h
  cases eq : matching i with
  | nil => simp [eq] at h
  | cons s l =>
    have hit : s ∈ matching i := by rw [eq]; simp
    have ok := List.mem_filter.mp hit
    exact dispatch i ih s ok.1 (of_decide_eq_true ok.2)


theorem repair451 (t : Nat) (ih : ∀ j, NewDown (451+576*t) j → Transfer j) :
    Transfer (451+576*t) := runRoute ih (route451 t)

#print axioms checked
#print axioms phase
#print axioms repair451
end Tail521Strict
