import R370OrbitAdapter
import NexoR370Job101ExternalBridgeNewRem
namespace NexoR370Job101ExternalBridgeW4632
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A : Prog := ⟨5216294268401875965,7387029288794456064⟩
def J : Prog := ⟨618925540635574149,876488338465357824⟩
def K1 : Prog := ⟨4699965824201391210,6655833320221310976⟩
def s1 (v : Nat) := 174072808303755230+246512345193381888*v
theorem eq1 (v : Nat) : K1.at v = 27*s1 v := by
  dsimp only [K1,Prog.at,s1]
  omega
theorem root1 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s1 v) := by
  refine ⟨⟨⟨2014,2048⟩,84996488429567+120367356051456*v,rfl,?_⟩,?_,?_,?_⟩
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
def K2 : Prog := ⟨132335797287591909,187406683791040512⟩
def s2 (v : Nat) := 4901325825466367+6940988288557056*v
theorem eq2 (v : Nat) : K2.at v = 27*s2 v := by
  dsimp only [K2,Prog.at,s2]
  omega
theorem root2 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s2 v) := by
  refine ⟨⟨⟨80621567,80621568⟩,60794225+86093442*v,rfl,?_⟩,?_,?_,?_⟩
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
def K3 : Prog := ⟨1487098561563721431,2105947261476274176⟩
def s3 (v : Nat) := 55077724502360053+77998046721343488*v
theorem eq3 (v : Nat) : K3.at v = 27*s3 v := by
  dsimp only [K3,Prog.at,s3]
  omega
theorem root3 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s3 v) := by
  refine ⟨⟨⟨232,243⟩,226657302478847+320979616137216*v,rfl,?_⟩,?_,?_,?_⟩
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
end NexoR370Job101ExternalBridgeW4632

namespace NexoR370Job101ExternalBridgeW4065
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A : Prog := ⟨4577909021222108157,7387029288794456064⟩
def J : Prog := ⟨543179634842271621,876488338465357824⟩
def K1 : Prog := ⟨4124770352083500138,6655833320221310976⟩
def s1 (v : Nat) := 152769272299388894+246512345193381888*v
theorem eq1 (v : Nat) : K1.at v = 27*s1 v := by
  dsimp only [K1,Prog.at,s1]
  omega
theorem root1 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s1 v) := by
  refine ⟨⟨⟨2014,2048⟩,74594371239935+120367356051456*v,rfl,?_⟩,?_,?_,?_⟩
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
def K2 : Prog := ⟨116140157947625445,187406683791040512⟩
def s2 (v : Nat) := 4301487331393535+6940988288557056*v
theorem eq2 (v : Nat) : K2.at v = 27*s2 v := by
  dsimp only [K2,Prog.at,s2]
  omega
theorem root2 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s2 v) := by
  refine ⟨⟨⟨80621567,80621568⟩,53354051+86093442*v,rfl,?_⟩,?_,?_,?_⟩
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
def K3 : Prog := ⟨1305103119213919959,2105947261476274176⟩
def s3 (v : Nat) := 48337152563478517+77998046721343488*v
theorem eq3 (v : Nat) : K3.at v = 27*s3 v := by
  dsimp only [K3,Prog.at,s3]
  omega
theorem root3 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s3 v) := by
  refine ⟨⟨⟨232,243⟩,198918323306495+320979616137216*v,rfl,?_⟩,?_,?_,?_⟩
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
end NexoR370Job101ExternalBridgeW4065

namespace NexoR370Job101ExternalBridgeW1797
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A : Prog := ⟨2024368032503036925,2462343096264818688⟩
def J : Prog := ⟨240196011669061509,292162779488452608⟩
def K1 : Prog := ⟨1823988463611935850,2218611106740436992⟩
def s1 (v : Nat) := 67555128281923550+82170781731127296*v
theorem eq1 (v : Nat) : K1.at v = 27*s1 v := by
  dsimp only [K1,Prog.at,s1]
  omega
theorem root1 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s1 v) := by
  refine ⟨⟨⟨2014,2048⟩,32985902481407+40122452017152*v,rfl,?_⟩,?_,?_,?_⟩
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
def K2 : Prog := ⟨51357600587759589,62468894597013504⟩
def s2 (v : Nat) := 1902133355102207+2313662762852352*v
theorem eq2 (v : Nat) : K2.at v = 27*s2 v := by
  dsimp only [K2,Prog.at,s2]
  omega
theorem root2 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s2 v) := by
  refine ⟨⟨⟨80621567,80621568⟩,23593355+28697814*v,rfl,?_⟩,?_,?_,?_⟩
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
def K3 : Prog := ⟨577121349814714071,701982420492091392⟩
def s3 (v : Nat) := 21374864807952373+25999348907114496*v
theorem eq3 (v : Nat) : K3.at v = 27*s3 v := by
  dsimp only [K3,Prog.at,s3]
  omega
theorem root3 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s3 v) := by
  refine ⟨⟨⟨232,243⟩,87962406617087+106993205379072*v,rfl,?_⟩,?_,?_,?_⟩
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
end NexoR370Job101ExternalBridgeW1797

namespace NexoR370Job101ExternalBridgeW55554
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A : Prog := ⟨62549369324641975293,1795048117177052823552⟩
def J : Prog := ⟨7421629270453124997,212986666247081951232⟩
def K1 : Prog := ⟨56357997272503417962,1617367496813778567168⟩
def s1 (v : Nat) := 2087333232314941406+59902499881991798784*v
theorem eq1 (v : Nat) : K1.at v = 27*s1 v := by
  dsimp only [K1,Prog.at,s1]
  omega
theorem root1 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s1 v) := by
  refine ⟨⟨⟨2014,2048⟩,1019205679841279+29249267520503808*v,rfl,?_⟩,?_,?_,?_⟩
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
def K2 : Prog := ⟨1586858454200770533,45539824161222844416⟩
def s2 (v : Nat) := 58772535340769279+1686660154119364608*v
theorem eq2 (v : Nat) : K2.at v = 27*s2 v := by
  dsimp only [K2,Prog.at,s2]
  omega
theorem root2 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s2 v) := by
  refine ⟨⟨⟨80621567,80621568⟩,728992709+20920706406*v,rfl,?_⟩,?_,?_,?_⟩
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
def K3 : Prog := ⟨17832022574503034583,511745184538734624768⟩
def s3 (v : Nat) := 660445280537149429+18953525353286467584*v
theorem eq3 (v : Nat) : K3.at v = 27*s3 v := by
  dsimp only [K3,Prog.at,s3]
  omega
theorem root3 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s3 v) := by
  refine ⟨⟨⟨232,243⟩,2717881812910079+77998046721343488*v,rfl,?_⟩,?_,?_,?_⟩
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
end NexoR370Job101ExternalBridgeW55554

namespace NexoR370Job101ExternalBridgeW58632
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A : Prog := ⟨66014889237903571965,66483263599150104576⟩
def J : Prog := ⟨7832821330473910149,7888395046188220416⟩
def K1 : Prog := ⟨59480486978286255210,59902499881991798784⟩
def s1 (v : Nat) := 2202980999195787230+2218611106740436992*v
theorem eq1 (v : Nat) : K1.at v = 27*s1 v := by
  dsimp only [K1,Prog.at,s1]
  omega
theorem root1 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s1 v) := by
  refine ⟨⟨⟨2014,2048⟩,1075674316013567+1083306204463104*v,rfl,?_⟩,?_,?_,?_⟩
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
def K2 : Prog := ⟨1674777639189159909,1686660154119364608⟩
def s2 (v : Nat) := 62028801451450367+62468894597013504*v
theorem eq2 (v : Nat) : K2.at v = 27*s2 v := by
  dsimp only [K2,Prog.at,s2]
  omega
theorem root2 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s2 v) := by
  refine ⟨⟨⟨80621567,80621568⟩,769382225+774840978*v,rfl,?_⟩,?_,?_,?_⟩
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
def K3 : Prog := ⟨18819997832973385431,18953525353286467584⟩
def s3 (v : Nat) := 697036956776792053+701982420492091392*v
theorem eq3 (v : Nat) : K3.at v = 27*s3 v := by
  dsimp only [K3,Prog.at,s3]
  omega
theorem root3 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s3 v) := by
  refine ⟨⟨⟨232,243⟩,2868464842702847+2888816545234944*v,rfl,?_⟩,?_,?_,?_⟩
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
end NexoR370Job101ExternalBridgeW58632

namespace NexoR370Job101ExternalBridgeW123189
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def A : Prog := ⟨138699609523942849533,199449790797450313728⟩
def J : Prog := ⟨16457033747225640837,23665185138564661248⟩
def K1 : Prog := ⟨124970600017994710122,179707499645975396352⟩
def s1 (v : Nat) := 4628540741407211486+6655833320221310976*v
theorem eq1 (v : Nat) : K1.at v = 27*s1 v := by
  dsimp only [K1,Prog.at,s1]
  omega
theorem root1 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s1 v) := by
  refine ⟨⟨⟨2014,2048⟩,2260029658890239+3249918613389312*v,rfl,?_⟩,?_,?_,?_⟩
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
def K2 : Prog := ⟨3518766861182484453,5059980462358093824⟩
def s2 (v : Nat) := 130324698562314239+187406683791040512*v
theorem eq2 (v : Nat) : K2.at v = 27*s2 v := by
  dsimp only [K2,Prog.at,s2]
  omega
theorem root2 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s2 v) := by
  refine ⟨⟨⟨80621567,80621568⟩,1616499179+2324522934*v,rfl,?_⟩,?_,?_,?_⟩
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
def K3 : Prog := ⟨39541478911943638743,56860576059859402752⟩
def s3 (v : Nat) := 1464499218960875509+2105947261476274176*v
theorem eq3 (v : Nat) : K3.at v = 27*s3 v := by
  dsimp only [K3,Prog.at,s3]
  omega
theorem root3 (v : Nat) : NexoR370PositiveComponentReturnCombined.NewRem (s3 v) := by
  refine ⟨⟨⟨232,243⟩,6026745757040639+8666449635704832*v,rfl,?_⟩,?_,?_,?_⟩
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
end NexoR370Job101ExternalBridgeW123189

namespace NexoR370Job101ProjectedBank
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rows : List (Nat × Nat) := [(852,2187),(4632,6561),(4065,6561),(1797,2187),(55554,1594323),(58632,59049),(123189,177147)]
def Covered (s : Nat) : Prop := ∃ r ∈ rows, ∃ v, 27*s=NexoPhase1021Shadow39.Whole (r.1+r.2*v)
def Test : Prop := ∀ s, NexoR370PositiveComponentReturnCombined.NewRem s → ¬Covered s → Transfer (27*s)
theorem pay (r : Nat × Nat) (hr : r∈rows) (v : Nat)
  (ih : ∀ t, NexoR370PositiveComponentReturnCombined.NewRem t → newRank (27*t)<newRank (NexoPhase1021Shadow39.Whole (r.1+r.2*v)) → Transfer (27*t)) :
  Transfer (NexoPhase1021Shadow39.Whole (r.1+r.2*v)) := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with h|h|h|h|h|h|h <;> subst r
  · have E : NexoPhase1021Shadow39.Whole (852+2187*v)=NexoR370Job101ExternalBridgeNewRem.A.at v := by
      dsimp [NexoPhase1021Shadow39.Whole,NexoR370Job101ExternalBridgeNewRem.A,Prog.at]; omega
    rw [E] at ih ⊢
    exact NexoR370Job101ExternalBridgeNewRem.pay v (fun t lt dom => ih t dom lt)
  · have E : NexoPhase1021Shadow39.Whole (4632+6561*v)=NexoR370Job101ExternalBridgeW4632.A.at v := by
      dsimp [NexoPhase1021Shadow39.Whole,NexoR370Job101ExternalBridgeW4632.A,Prog.at]; omega
    rw [E] at ih ⊢
    exact NexoR370Job101ExternalBridgeW4632.pay v (fun t lt dom => ih t dom lt)
  · have E : NexoPhase1021Shadow39.Whole (4065+6561*v)=NexoR370Job101ExternalBridgeW4065.A.at v := by
      dsimp [NexoPhase1021Shadow39.Whole,NexoR370Job101ExternalBridgeW4065.A,Prog.at]; omega
    rw [E] at ih ⊢
    exact NexoR370Job101ExternalBridgeW4065.pay v (fun t lt dom => ih t dom lt)
  · have E : NexoPhase1021Shadow39.Whole (1797+2187*v)=NexoR370Job101ExternalBridgeW1797.A.at v := by
      dsimp [NexoPhase1021Shadow39.Whole,NexoR370Job101ExternalBridgeW1797.A,Prog.at]; omega
    rw [E] at ih ⊢
    exact NexoR370Job101ExternalBridgeW1797.pay v (fun t lt dom => ih t dom lt)
  · have E : NexoPhase1021Shadow39.Whole (55554+1594323*v)=NexoR370Job101ExternalBridgeW55554.A.at v := by
      dsimp [NexoPhase1021Shadow39.Whole,NexoR370Job101ExternalBridgeW55554.A,Prog.at]; omega
    rw [E] at ih ⊢
    exact NexoR370Job101ExternalBridgeW55554.pay v (fun t lt dom => ih t dom lt)
  · have E : NexoPhase1021Shadow39.Whole (58632+59049*v)=NexoR370Job101ExternalBridgeW58632.A.at v := by
      dsimp [NexoPhase1021Shadow39.Whole,NexoR370Job101ExternalBridgeW58632.A,Prog.at]; omega
    rw [E] at ih ⊢
    exact NexoR370Job101ExternalBridgeW58632.pay v (fun t lt dom => ih t dom lt)
  · have E : NexoPhase1021Shadow39.Whole (123189+177147*v)=NexoR370Job101ExternalBridgeW123189.A.at v := by
      dsimp [NexoPhase1021Shadow39.Whole,NexoR370Job101ExternalBridgeW123189.A,Prog.at]; omega
    rw [E] at ih ⊢
    exact NexoR370Job101ExternalBridgeW123189.pay v (fun t lt dom => ih t dom lt)
theorem reduceByProjectedRank (test : Test) : ∀ s, NexoR370PositiveComponentReturnCombined.NewRem s → Transfer (27*s) := by
  have H : ∀ n : Nat, ∀ s, newRank (27*s)=n → NexoR370PositiveComponentReturnCombined.NewRem s → Transfer (27*s) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s e rem
      by_cases cover : Covered s
      · obtain ⟨r,hr,v,eq⟩ := cover
        rw [eq]
        apply pay r hr v
        intro t h lt
        exact ih (newRank (27*t)) (by rwa [←eq,e] at lt) t rfl h
      · exact test s rem cover
  exact fun s rem => H _ s rfl rem
theorem equivalent : Test ↔ NexoR370PositiveComponentReturnCombined.Test :=
  ⟨fun test s rem => (R370OrbitAdapter.transfer_eq (27*s)).mpr (reduceByProjectedRank test s rem),
    fun test s rem _ => (R370OrbitAdapter.transfer_eq (27*s)).mp (test s rem)⟩
#print axioms pay
#print axioms reduceByProjectedRank
#print axioms equivalent
end NexoR370Job101ProjectedBank
