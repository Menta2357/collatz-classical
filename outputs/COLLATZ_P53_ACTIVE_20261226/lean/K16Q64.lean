import J22Rest28Phase33Q64
namespace K16Q64
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def A : Prog := ⟨757286210831415027879,1514571848868138319872⟩
def B : Prog := ⟨47976129194552664019,95952222101012742144⟩
def I : Prog := ⟨134780675707056043741,269561249468963094528⟩
def J : Prog := ⟨2105948057922750675,4211894522952548352⟩
def P : Prog := ⟨21322724086467850677,42645432044894552064⟩
def y : Prog := ⟨18236505085431763402,36472996377170786403⟩
def z : Prog := ⟨675426114275250496,1350851717672992089⟩
def guard (u : Nat) := ReverseQ64.GoodQ (z.at u)
theorem ij (u : Nat) (g : guard u) :
    Converges ((yp I).at u) → Converges ((xp J).at u) := by
  have l := shift_meet (yp I) 33 ⟨9*z.a+2,9*z.d⟩ 0 (by decide +kernel) u
  have r := shift_meet z 0 (xp J) 27 (by decide +kernel) u
  have e : (Prog.mk (9*z.a+2) (9*z.d)).at u = 9*z.at u+2 := by
    dsimp [Prog.at]
    rw [Nat.mul_assoc,Nat.mul_add]
    omega
  rw [e] at l
  exact fun h => r (ReverseQ64.bridge _ g (l h))
theorem conditional (u : Nat) (g : guard u)
    (ab : Converges (3*y.at u-1) → Converges (y.at u))
    (bb : Transfer (B.at u)) (ii : Transfer (I.at u))
    (jj : Transfer (J.at u)) (pp : Transfer (P.at u)) : Transfer (A.at u) := by
  have a := shift_meet (xp A) 45 ⟨54709515256295290205,109418989131512359209⟩ 0 (by decide +kernel) u
  have r := shift_meet y 0 (xp B) 22 (by decide +kernel) u
  have bi := shift_meet (yp B) 22 (xp I) 33 (by decide +kernel) u
  have link := ij u g
  have jp := shift_meet (yp J) 27 (xp P) 24 (by decide +kernel) u
  have pa := shift_meet (yp P) 24 (yp A) 45 (by decide +kernel) u
  rw [xp_at] at a r bi link jp
  rw [yp_at] at bi link jp pa
  rw [yp_at] at pa
  have e : (Prog.mk 54709515256295290205 109418989131512359209).at u = 3*y.at u-1 := by
    dsimp [Prog.at,y]
    omega
  rw [e] at a
  exact fun h => pa (pp (jp (jj (link (ii (bi (bb (r (ab (a h))))))))))
end K16Q64
