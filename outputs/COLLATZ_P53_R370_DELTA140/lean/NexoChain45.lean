import NexoPhysical44
namespace NexoChain45
open CollatzCharacterBridge.CoberturaInverted NexoMatch42 NexoBase43 NexoPhysical44 K2Period
open TerrasClock (orbit shortcut)
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192
theorem merge {a b c : Nat} (h : (List.range' a b).all valid = true)
    (k : (List.range' (a+1*b) c).all valid = true) :
    (List.range' a (b+c)).all valid = true := by
  rw [← List.range'_append, List.all_append, h, k]
  rfl
theorem full : (List.range' 0 824).all valid = true := by
  exact merge (a:=0) (b:=32) (c:=792) blockOK0 (merge (a:=32) (b:=32) (c:=760) blockOK1 (merge (a:=64) (b:=32) (c:=728) blockOK2 (merge (a:=96) (b:=32) (c:=696) blockOK3 (merge (a:=128) (b:=32) (c:=664) blockOK4 (merge (a:=160) (b:=32) (c:=632) blockOK5 (merge (a:=192) (b:=32) (c:=600) blockOK6 (merge (a:=224) (b:=32) (c:=568) blockOK7 (merge (a:=256) (b:=32) (c:=536) blockOK8 (merge (a:=288) (b:=32) (c:=504) blockOK9 (merge (a:=320) (b:=32) (c:=472) blockOK10 (merge (a:=352) (b:=32) (c:=440) blockOK11 (merge (a:=384) (b:=32) (c:=408) blockOK12 (merge (a:=416) (b:=32) (c:=376) blockOK13 (merge (a:=448) (b:=32) (c:=344) blockOK14 (merge (a:=480) (b:=32) (c:=312) blockOK15 (merge (a:=512) (b:=32) (c:=280) blockOK16 (merge (a:=544) (b:=32) (c:=248) blockOK17 (merge (a:=576) (b:=32) (c:=216) blockOK18 (merge (a:=608) (b:=32) (c:=184) blockOK19 (merge (a:=640) (b:=32) (c:=152) blockOK20 (merge (a:=672) (b:=32) (c:=120) blockOK21 (merge (a:=704) (b:=32) (c:=88) blockOK22 (merge (a:=736) (b:=32) (c:=56) blockOK23 (merge (a:=768) (b:=32) (c:=24) blockOK24 (blockOK25)))))))))))))))))))))))))
theorem physical (n z : Nat) (hn : n < 824) :
    orbit (X (idx n z)) (ticks n) = Y (label v (n+1) z) := by
  apply links
  exact List.all_eq_true.mp full n (List.mem_range'.mpr ⟨n, hn, by simp⟩)
theorem terminal (z : Nat) : X (idx 824 z) = 2^(exp z + 64) := by
  have a : 3*(src 824).1=M := by decide +kernel
  have b : M*14554241653716343095 + (3*(src 824).2+2)=r*2^64 := by decide +kernel
  unfold X idx v
  rw [Nat.mul_add, ← Nat.mul_assoc, a, Nat.mul_add M, Nat.add_assoc, Nat.add_assoc, b,
      Nat.pow_add, book, Nat.add_mul, Nat.mul_right_comm M, Nat.mul_assoc M, Nat.add_comm]
theorem powConverges (t : Nat) : Converges (2^t) := by
  induction t with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    apply (converges_shift _ 1).mp
    change Converges (shortcut (2^(t+1)))
    rw [Nat.pow_succ]
    have h : ∀ a : Nat, shortcut (a*2)=a := by
      intro a
      unfold shortcut
      rw [if_neg (by omega)]
      omega
    rw [h]
    exact ih
def Rest (z : Nat) := ∀ n : Nat, 0<n → n≤824 → n ∉ K2Paid458.positions → Transfer (label v n z)
theorem start (z : Nat) (h : Rest z) : Converges (X (idx 0 z)) := by
  have aux : ∀ k n : Nat, n+k=824 → Converges (X (idx n z)) := by
    intro k
    induction k with
    | zero =>
      intro n hn
      have : n=824 := by omega
      rw [this, terminal]
      exact powConverges _
    | succ k ih =>
      intro n hn
      have prev := ih (n+1) (by omega)
      have nxt : idx (n+1) z = label v (n+1) z := by simp [idx,src,label]
      rw [nxt] at prev
      apply (converges_shift _ (ticks n)).mp
      rw [physical n z (by omega)]
      by_cases hp : n+1 ∈ K2Paid458.positions
      · exact NexoBase43.paid _ hp z prev
      · exact h _ (by omega) (by omega) hp prev
  exact aux 824 0 rfl
end NexoChain45
