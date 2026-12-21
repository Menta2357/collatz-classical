import FrontierQuarterMiddle

namespace FrontierQuarterOdd
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

open FrontierQuarterMiddle (origin W L)

def A (u : Nat) := 143228778666546259+109561042308169728*u
def J (u : Nat) := 17662621511495679+13510798882111488*u
def K (u : Nat) := 2207827688936959+1688849860263936*u

theorem gates : ∀ r : Fin 27, r.val%9≠1 →
    GapSkewFast103.good (A r.val) (109561042308169728*27) (J r.val) (13510798882111488*27)=true ∧
    GapSkewFast103.good (A r.val) (109561042308169728*27) (K r.val) (1688849860263936*27)=true
    := by
  decide +kernel

theorem transfer (u : Nat) (ok : u%9≠1) (ih : Below (origin u)) : Transfer (origin u) := by
  have ha : origin u = A u := by rfl
  have ihA := CentralBridge.below _ ih
  rw [ha] at ihA
  let r := u%27
  let v := u/27
  have e : r+27*v=u := Nat.mod_add_div u 27
  have nz : r%9≠1 := by
    have eq : r%9=u%9 := Nat.mod_mod_of_dvd u (by decide : 9 ∣ 27)
    exact fun h => ok (eq.symm.trans h)
  obtain ⟨gj,gk⟩ := gates ⟨r,Nat.mod_lt _ (by decide)⟩ nz
  have eA : A r +(109561042308169728*27)*v = A u := by
    unfold A
    rw [←e]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have eJ : J r +(13510798882111488*27)*v = J u := by
    unfold J
    rw [←e]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have eK : K r +(1688849860263936*27)*v = K u := by
    unfold K
    rw [←e]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [←eA] at ihA
  have hj := GapSkewFast103.paid (A r) _ (J r) _ v ihA gj
    (by unfold J; intro w; omega) (by unfold J; intro w; omega)
    (by unfold J; intro w; omega) (by unfold J; intro w; omega)
  have hk := GapSkewFast103.paid (A r) _ (K r) _ v ihA gk
    (by unfold K; intro w; omega) (by unfold K; intro w; omega)
    (by unfold K; intro w; omega) (by unfold K; intro w; omega)
  rw [eJ] at hj
  rw [eK] at hk
  let b := 22765601264+17414258688*u
  have hA : Salida545875.a b = origin u := by unfold Salida545875.a b origin; omega
  have hB : Salida545875.b b = 1258846687498941+962938848411648*u := by
    unfold Salida545875.b b
    omega
  have m0 := shift_meet (xp ⟨143228778666546259,109561042308169728⟩) 0
    (xp ⟨17662621511495679,13510798882111488⟩) 16 (by decide +kernel) u
  have m1 := shift_meet (yp ⟨17662621511495679,13510798882111488⟩) 41
    ⟨20416343458591466,15617223649253376⟩ 0 (by decide +kernel) u
  have m2 := shift_meet ⟨252053622945575,192805230237696⟩ 0
    (xp ⟨2207827688936959,1688849860263936⟩) 38 (by decide +kernel) u
  have m3 := shift_meet (yp ⟨2207827688936959,1688849860263936⟩) 37
    (xp ⟨1258846687498941,962938848411648⟩) 14 (by decide +kernel) u
  rw [xp_at,xp_at] at m0
  rw [yp_at] at m1
  rw [xp_at] at m2
  rw [yp_at,xp_at] at m3
  change Converges (X (A u)) → Converges (X (J u)) at m0
  have hLW : 81*W u-109=20416343458591466+15617223649253376*u := by unfold W; omega
  change Converges (Y (J u)) → Converges (20416343458591466+15617223649253376*u) at m1
  rw [←hLW] at m1
  change Converges (W u) → Converges (X (K u)) at m2
  change Converges (Y (K u)) → Converges (X (1258846687498941+962938848411648*u)) at m3
  rw [←hB] at m3
  have mid := FrontierQuarterMiddle.middle u ih
  have hm : L u = 81*W u-109 := by unfold L W; omega
  rw [hm] at mid
  have p := CentralBridge.below _ ih
  rw [←hA] at p ⊢
  apply Salida545875.viaExit b p
  intro hx
  rw [hA,ha] at hx
  exact m3 (hk (m2 (mid (m1 (hj (m0 hx))))))
#print axioms gates
#print axioms transfer

end FrontierQuarterOdd
