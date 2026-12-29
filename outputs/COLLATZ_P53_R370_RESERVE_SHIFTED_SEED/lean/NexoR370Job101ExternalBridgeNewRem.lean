import NexoR370PositiveComponentReturnCombined
import NexoR370CommonRankAudit
import Job101Phase1021Shadow39Delta
namespace NexoR370Job101ExternalBridgeNewRem
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A : Prog := ⟨960392620536757245,2462343096264818688⟩
def J : Prog := ⟨113952835346890629,292162779488452608⟩
def K1 : Prog := ⟨865329343415450730,2218611106740436992⟩
def s1 (v : Nat) := 32049234941312990+82170781731127296*v
theorem eq1 (v : Nat) : K1.at v = 27*s1 v := by
  dsimp only [K1,Prog.at,s1]
  omega
theorem root1 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s1 v) := by
  refine ⟨⟨⟨2014,2048⟩,15649040498687+40122452017152*v,rfl,?_⟩,?_,?_,?_⟩
  · dsimp [s1,Pruned370.Prog.eval]
    omega
  · rintro ⟨z,e⟩
    dsimp [s1,NexoR370PositiveComponentUniform.target,Pruned370.Prog.eval] at e
    omega
  · rintro ⟨z,_,e⟩
    dsimp [s1,NexoR370PositiveComponentAdaptive.O,Pruned370.Prog.eval] at e
    omega
  · rintro ⟨z,_,e⟩
    dsimp [s1,NexoR370PositiveComponentAdaptive.O,Pruned370.Prog.eval] at e
    omega
theorem price1 (v : Nat) : newRank (K1.at v)<newRank (A.at v) :=
  NexoR370CommonRankAudit.sound ⟨A.a,A.d,K1.a,K1.d⟩ (by decide +kernel) v
def K2 : Prog := ⟨24364868354482149,62468894597013504⟩
def s2 (v : Nat) := 902402531647487+2313662762852352*v
theorem eq2 (v : Nat) : K2.at v = 27*s2 v := by
  dsimp only [K2,Prog.at,s2]
  omega
theorem root2 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s2 v) := by
  refine ⟨⟨⟨80621567,80621568⟩,11193065+28697814*v,rfl,?_⟩,?_,?_,?_⟩
  · dsimp [s2,Pruned370.Prog.eval]
    omega
  · rintro ⟨z,e⟩
    dsimp [s2,NexoR370PositiveComponentUniform.target,Pruned370.Prog.eval] at e
    omega
  · rintro ⟨z,_,e⟩
    dsimp [s2,NexoR370PositiveComponentAdaptive.O,Pruned370.Prog.eval] at e
    omega
  · rintro ⟨z,_,e⟩
    dsimp [s2,NexoR370PositiveComponentAdaptive.O,Pruned370.Prog.eval] at e
    omega
theorem price2 (v : Nat) : newRank (K2.at v)<newRank (A.at v) :=
  NexoR370CommonRankAudit.sound ⟨A.a,A.d,K2.a,K2.d⟩ (by decide +kernel) v
def K3 : Prog := ⟨273795612565044951,701982420492091392⟩
def s3 (v : Nat) := 10140578243149813+25999348907114496*v
theorem eq3 (v : Nat) : K3.at v = 27*s3 v := by
  dsimp only [K3,Prog.at,s3]
  omega
theorem root3 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s3 v) := by
  refine ⟨⟨⟨232,243⟩,41730774663167+106993205379072*v,rfl,?_⟩,?_,?_,?_⟩
  · dsimp [s3,Pruned370.Prog.eval]
    omega
  · rintro ⟨z,e⟩
    dsimp [s3,NexoR370PositiveComponentUniform.target,Pruned370.Prog.eval] at e
    omega
  · rintro ⟨z,_,e⟩
    dsimp [s3,NexoR370PositiveComponentAdaptive.O,Pruned370.Prog.eval] at e
    omega
  · rintro ⟨z,_,e⟩
    dsimp [s3,NexoR370PositiveComponentAdaptive.O,Pruned370.Prog.eval] at e
    omega
theorem price3 (v : Nat) : newRank (K3.at v)<newRank (A.at v) :=
  NexoR370CommonRankAudit.sound ⟨A.a,A.d,K3.a,K3.d⟩ (by decide +kernel) v
def Hyp (v : Nat) := ∀ t, newRank (27*t)<newRank (A.at v) → NexoR370PositiveComponentReturnCombined.NewRem t → Transfer (27*t)
theorem external (v : Nat) (ih : Hyp v) : Transfer (J.at v) := by
  have p1 := ih (s1 v) (by rw [← eq1]; exact price1 v) (root1 v)
  have p2 := ih (s2 v) (by rw [← eq2]; exact price2 v) (root2 v)
  have p3 := ih (s3 v) (by rw [← eq3]; exact price3 v) (root3 v)
  rw [←eq1] at p1
  rw [←eq2] at p2
  rw [←eq3] at p3
  have Hx := shift_meet (xp J) 9 (xp K1) 4 (by decide +kernel) v
  have H1 := shift_meet (yp K1) 28 (xp K2) 7 (by decide +kernel) v
  have H2 := shift_meet (yp K2) 0 (xp K3) 13 (by decide +kernel) v
  have Hy := shift_meet (yp K3) 22 (yp J) 35 (by decide +kernel) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,xp_at] at H1 H2
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (p3 (H2 (p2 (H1 (p1 (Hx H))))))
theorem pay (v : Nat) (ih : Hyp v) : Transfer (A.at v) := by
  have Hx := shift_meet (xp A) 17 (xp J) 6 (by decide +kernel) v
  have Hy := shift_meet (yp J) 39 (yp A) 50 (by decide +kernel) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (external v ih (Hx H))
#print axioms external
#print axioms pay
end NexoR370Job101ExternalBridgeNewRem
