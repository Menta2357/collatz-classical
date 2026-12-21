import CentralBridge

namespace FrontierHalf
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def origin (u : Nat) := 88448257512461395+109561042308169728*u
def W (u : Nat) := 155651007826727+192805230237696*u

def A (u : Nat) := 88448257512461395+109561042308169728*u
def J (u : Nat) := 10907222070439935+13510798882111488*u
def K (u : Nat) := 1363402758804991+1688849860263936*u

theorem gates : ∀ r : Fin 27, r.val%9≠6 →
    GapSkewFast103.good (A r.val) (109561042308169728*27) (J r.val) (13510798882111488*27)=true ∧
    GapSkewFast103.good (A r.val) (109561042308169728*27) (K r.val) (1688849860263936*27)=true
    ∧ GapSkewFast103.good (A r.val) (109561042308169728*27) (3320554833636819+4113178245070848*r.val) (4113178245070848*27)=true
    ∧ GapSkewFast103.good (A r.val) (109561042308169728*27) (14592281983755+18075490334784*r.val) (18075490334784*27)=true := by
  decide +kernel

theorem transfer (u : Nat) (ok : u%9≠6) (ih : Below (origin u)) : Transfer (origin u) := by
  have ha : origin u = A u := by rfl
  have ihA := CentralBridge.below _ ih
  rw [ha] at ihA
  let r := u%27
  let v := u/27
  have e : r+27*v=u := Nat.mod_add_div u 27
  have nz : r%9≠6 := by
    have eq : r%9=u%9 := Nat.mod_mod_of_dvd u (by decide : 9 ∣ 27)
    exact fun h => ok (eq.symm.trans h)
  obtain ⟨gj,gk,gm,gn⟩ := gates ⟨r,Nat.mod_lt _ (by decide)⟩ nz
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
  let b := 14058471920+17414258688*u
  have hA : Salida545875.a b = origin u := by unfold Salida545875.a b origin; omega
  have hB : Salida545875.b b = 777377263293117+962938848411648*u := by
    unfold Salida545875.b b
    omega
  have m0 := shift_meet (xp ⟨88448257512461395,109561042308169728⟩) 0
    (xp ⟨10907222070439935,13510798882111488⟩) 16 (by decide +kernel) u
  have m1 := shift_meet (yp ⟨10907222070439935,13510798882111488⟩) 41
    ⟨12607731633964778,15617223649253376⟩ 0 (by decide +kernel) u
  have m2 := shift_meet ⟨155651007826727,192805230237696⟩ 0
    (xp ⟨1363402758804991,1688849860263936⟩) 38 (by decide +kernel) u
  have m3 := shift_meet (yp ⟨1363402758804991,1688849860263936⟩) 37
    (xp ⟨777377263293117,962938848411648⟩) 14 (by decide +kernel) u
  rw [xp_at,xp_at] at m0
  rw [yp_at] at m1
  rw [xp_at] at m2
  rw [yp_at,xp_at] at m3
  change Converges (X (A u)) → Converges (X (J u)) at m0
  have hLW : 81*W u-109=12607731633964778+15617223649253376*u := by unfold W; omega
  change Converges (Y (J u)) → Converges (12607731633964778+15617223649253376*u) at m1
  rw [←hLW] at m1
  change Converges (W u) → Converges (X (K u)) at m2
  change Converges (Y (K u)) → Converges (X (777377263293117+962938848411648*u)) at m3
  rw [←hB] at m3
  have em : (3320554833636819+4113178245070848*r)+(4113178245070848*27)*v = 3320554833636819+4113178245070848*u := by
    rw [←e]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have en : (14592281983755+18075490334784*r)+(18075490334784*27)*v = 14592281983755+18075490334784*u := by
    rw [←e]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have pm := GapSkewFast103.paid (A r) _ _ _ v ihA gm
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  have pn := GapSkewFast103.paid (A r) _ _ _ v ihA gn
    (by intro w; omega) (by intro w; omega) (by intro w; omega) (by intro w; omega)
  rw [em] at pm
  rw [en] at pn
  have t0 := shift_meet ⟨12607731633964778,15617223649253376⟩ 11
    (xp ⟨3320554833636819,4113178245070848⟩) 17 (by decide +kernel) u
  have t1 := shift_meet (yp ⟨3320554833636819,4113178245070848⟩) 15
    (xp ⟨14592281983755,18075490334784⟩) 4 (by decide +kernel) u
  have t2 := shift_meet (yp ⟨14592281983755,18075490334784⟩) 0
    ⟨155651007826727,192805230237696⟩ 5 (by decide +kernel) u
  rw [xp_at] at t0
  rw [yp_at,xp_at] at t1
  rw [yp_at] at t2
  change Converges (12607731633964778+15617223649253376*u) → Converges (X (3320554833636819+4113178245070848*u)) at t0
  rw [←hLW] at t0
  have mid : Converges (81*W u-109) → Converges (W u) := fun hx => t2 (pn (t1 (pm (t0 hx))))
  have p := CentralBridge.below _ ih
  rw [←hA] at p ⊢
  apply Salida545875.viaExit b p
  intro hx
  rw [hA,ha] at hx
  exact m3 (hk (m2 (mid (m1 (hj (m0 hx))))))
#print axioms gates
#print axioms transfer

end FrontierHalf
