import CentralBridge

namespace FrontierOuter
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open NineCRT (origin)
open CentralBridge (Below W)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def A (u : Nat) := 88448257512461395+219122084616339456*u
def J (u : Nat) := 10907222070439935+27021597764222976*u
def K (u : Nat) := 1363402758804991+3377699720527872*u

theorem gates : ∀ r : Fin 27, r.val%9≠3 →
    GapSkewFast103.good (A r.val) (219122084616339456*27) (J r.val) (27021597764222976*27)=true ∧
    GapSkewFast103.good (A r.val) (219122084616339456*27) (K r.val) (3377699720527872*27)=true := by
  decide +kernel

theorem transfer (u : Nat) (ok : u%9≠3) (ih : Below (origin u)) : Transfer (origin u) := by
  have ha : origin u = A u := by unfold origin NineCRT.idx A; omega
  have ihA := CentralBridge.below _ ih
  rw [ha] at ihA
  let r := u%27
  let v := u/27
  have e : r+27*v=u := Nat.mod_add_div u 27
  have nz : r%9≠3 := by
    have eq : r%9=u%9 := Nat.mod_mod_of_dvd u (by decide : 9 ∣ 27)
    exact fun h => ok (eq.symm.trans h)
  obtain ⟨gj,gk⟩ := gates ⟨r,Nat.mod_lt _ (by decide)⟩ nz
  have eA : A r +(219122084616339456*27)*v = A u := by
    unfold A
    rw [←e]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have eJ : J r +(27021597764222976*27)*v = J u := by
    unfold J
    rw [←e]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have eK : K r +(3377699720527872*27)*v = K u := by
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
  let b := 14058471920+34828517376*u
  have hA : Salida545875.a b = origin u := by unfold Salida545875.a b origin NineCRT.idx; omega
  have hB : Salida545875.b b = 777377263293117+1925877696823296*u := by
    unfold Salida545875.b b
    omega
  have m0 := shift_meet (xp ⟨88448257512461395,219122084616339456⟩) 0
    (xp ⟨10907222070439935,27021597764222976⟩) 16 (by decide +kernel) u
  have m1 := shift_meet (yp ⟨10907222070439935,27021597764222976⟩) 41
    ⟨12607731633964778,31234447298506752⟩ 0 (by decide +kernel) u
  have m2 := shift_meet ⟨155651007826727,385610460475392⟩ 0
    (xp ⟨1363402758804991,3377699720527872⟩) 38 (by decide +kernel) u
  have m3 := shift_meet (yp ⟨1363402758804991,3377699720527872⟩) 37
    (xp ⟨777377263293117,1925877696823296⟩) 14 (by decide +kernel) u
  rw [xp_at,xp_at] at m0
  rw [yp_at] at m1
  rw [xp_at] at m2
  rw [yp_at,xp_at] at m3
  change Converges (X (A u)) → Converges (X (J u)) at m0
  have hLW : 81*W u-109=12607731633964778+31234447298506752*u := by unfold W; omega
  change Converges (Y (J u)) → Converges (12607731633964778+31234447298506752*u) at m1
  rw [←hLW] at m1
  change Converges (W u) → Converges (X (K u)) at m2
  change Converges (Y (K u)) → Converges (X (777377263293117+1925877696823296*u)) at m3
  rw [←hB] at m3
  have mid := CentralBridge.middle u ih
  have p := CentralBridge.below _ ih
  rw [←hA] at p ⊢
  apply Salida545875.viaExit b p
  intro hx
  rw [hA,ha] at hx
  exact m3 (hk (m2 (mid (m1 (hj (m0 hx))))))
#print axioms gates
#print axioms transfer

end FrontierOuter
