import RedV55Gap3Center
namespace RedV77SiblingBank
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock RedV55Gap3Center
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def tRef (v : Nat) := 11887+16384*v
def Zref : Prog := ⟨Q19Second.z.at (tRef 0),Q19Second.z.d*16384⟩
def Vref : Prog := ⟨Q19Second.highZ.at (tRef 0),Q19Second.highZ.d*16384⟩
theorem zRefAt (w : Nat) : Zref.at w=Q19Second.z.at (tRef w) := by
  dsimp [Zref,tRef,Q19Second.z,Prog.at]; omega
theorem vRefAt (w : Nat) : Vref.at w=Q19Second.highZ.at (tRef w) := by
  dsimp [Vref,tRef,Q19Second.highZ,Q19Second.z,Prog.at]; omega
def S0 : Prog := ⟨5553378449137191525074278268761062692072097,7653767462319861278374581146931781366185984⟩
def S1 : Prog := ⟨2342831533229752674640711144633573323217915,3228933148166191476814276421361845263859712⟩
def S2 : Prog := ⟨16269663425206615796116049615510925855679,22423146862265218588988030703901703221248⟩
def S3 : Prog := ⟨65078653700826463184464198462043703422719,89692587449060874355952122815606812884992⟩
def Oref : Prog := ⟨Q19Second.org (tRef 0),Q19Second.D*16384⟩
theorem orgAt (w : Nat) : Oref.at w=Q19Second.org (tRef w) := by
  dsimp [Oref,tRef,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad,Prog.at]
  omega
theorem weightS0 : AutoRank.high weights522 S0.a S0.d=1 := by decide +kernel
theorem priceS0 (w : Nat) : NewDown (Q19Second.org (tRef w)) (S0.at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*Oref.at w+1) (show 1≤AutoRank.wt weights522 (Oref.at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 S0.a S0.d w
  rw [weightS0] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*S0.at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [S0,Oref,Prog.at,tRef,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega


theorem okS0 : Q19Exact.checkLeaf S0 := by decide +kernel
theorem sepS0 : Q19Exact.separate S0 := by decide +kernel
theorem gateS0 : JointGate92V7Last22Guard.AvoidGate S0.a S0.d := by decide +kernel
theorem paidS0 (w : Nat) (get : Get (Q19Second.org (tRef w))) : Transfer (S0.at w) :=
  Q19Exact.payExact okS0 sepS0 (priceS0 w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq S0 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq S0 1021)⟩ gateS0 get
theorem weightS1 : AutoRank.high weights522 S1.a S1.d=1 := by decide +kernel
theorem priceS1 (w : Nat) : NewDown (Q19Second.org (tRef w)) (S1.at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*Oref.at w+1) (show 1≤AutoRank.wt weights522 (Oref.at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 S1.a S1.d w
  rw [weightS1] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*S1.at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [S1,Oref,Prog.at,tRef,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega


theorem okS1 : Q19Exact.checkLeaf S1 := by decide +kernel
theorem sepS1 : Q19Exact.separate S1 := by decide +kernel
theorem gateS1 : JointGate92V7Last22Guard.AvoidGate S1.a S1.d := by decide +kernel
theorem paidS1 (w : Nat) (get : Get (Q19Second.org (tRef w))) : Transfer (S1.at w) :=
  Q19Exact.payExact okS1 sepS1 (priceS1 w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq S1 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq S1 1021)⟩ gateS1 get
theorem weightS2 : AutoRank.high weights522 S2.a S2.d=1 := by decide +kernel
theorem priceS2 (w : Nat) : NewDown (Q19Second.org (tRef w)) (S2.at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*Oref.at w+1) (show 1≤AutoRank.wt weights522 (Oref.at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 S2.a S2.d w
  rw [weightS2] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*S2.at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [S2,Oref,Prog.at,tRef,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega


theorem okS2 : Q19Exact.checkLeaf S2 := by decide +kernel
theorem sepS2 : Q19Exact.separate S2 := by decide +kernel
theorem gateS2 : JointGate92V7Last22Guard.AvoidGate S2.a S2.d := by decide +kernel
theorem paidS2 (w : Nat) (get : Get (Q19Second.org (tRef w))) : Transfer (S2.at w) :=
  Q19Exact.payExact okS2 sepS2 (priceS2 w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq S2 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq S2 1021)⟩ gateS2 get
theorem weightS3 : AutoRank.high weights522 S3.a S3.d=1 := by decide +kernel
theorem priceS3 (w : Nat) : NewDown (Q19Second.org (tRef w)) (S3.at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*Oref.at w+1) (show 1≤AutoRank.wt weights522 (Oref.at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 S3.a S3.d w
  rw [weightS3] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*S3.at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [S3,Oref,Prog.at,tRef,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega


theorem okS3 : Q19Exact.checkLeaf S3 := by decide +kernel
theorem sepS3 : Q19Exact.separate S3 := by decide +kernel
theorem gateS3 : JointGate92V7Last22Guard.AvoidGate S3.a S3.d := by decide +kernel
theorem paidS3 (w : Nat) (get : Get (Q19Second.org (tRef w))) : Transfer (S3.at w) :=
  Q19Exact.payExact okS3 sepS3 (priceS3 w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq S3 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq S3 1021)⟩ gateS3 get
theorem bridge (w : Nat) (get : Get (Q19Second.org (tRef w))) :
    Converges (Q19Second.z.at (tRef w)) → Converges (Q19Second.highZ.at (tRef w)) := by
  have H0 := shift_meet Zref 14 (xp S3) 14 (by decide +kernel) w
  have H1 := shift_meet (yp S3) 14 (xp S0) 22 (by decide +kernel) w
  have H2 := shift_meet (yp S0) 22 (xp S1) 16 (by decide +kernel) w
  have H3 := shift_meet (yp S1) 16 (xp S2) 12 (by decide +kernel) w
  have H4 := shift_meet (yp S2) 12 Vref 14 (by decide +kernel) w
  rw [zRefAt,xp_at] at H0
  rw [yp_at,xp_at] at H1
  rw [yp_at,xp_at] at H2 H3
  rw [yp_at,vRefAt] at H4
  exact fun H => H4 (paidS2 w get (H3 (paidS1 w get (H2 (paidS0 w get (H1 (paidS3 w get (H0 H))))))))
theorem paid (v : Nat) (get : Get (Q19Second.org (tRef v))) : Transfer (Q19Second.org (tRef v)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (tRef v)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (tRef v)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge v get (L h)))
#print axioms paid
#print axioms bridge
#print axioms priceS0
#print axioms priceS1
#print axioms priceS2
#print axioms priceS3
end RedV77SiblingBank
