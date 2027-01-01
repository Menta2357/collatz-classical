import RedV55Gap3Center
namespace RedV78GapTwoBank
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock RedV55Gap3Center
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def tRef (v : Nat) := 7791+8192*v
def Zref : Prog := ⟨Q19Second.z.at (tRef 0),Q19Second.z.d*8192⟩
def Vref : Prog := ⟨Q19Second.highZ.at (tRef 0),Q19Second.highZ.d*8192⟩
theorem zRefAt (w : Nat) : Zref.at w=Q19Second.z.at (tRef w) := by
  dsimp [Zref,tRef,Q19Second.z,Prog.at]; omega
theorem vRefAt (w : Nat) : Vref.at w=Q19Second.highZ.at (tRef w) := by
  dsimp [Vref,tRef,Q19Second.highZ,Q19Second.z,Prog.at]; omega
def S0 : Prog := ⟨3639936583557226205480632982028117350525601,3826883731159930639187290573465890683092992⟩
def S1 : Prog := ⟨1535598246188204805437142039293112007252987,1614466574083095738407138210680922631929856⟩
def S2 : Prog := ⟨10663876709640311148869041939535500050367,11211573431132609294494015351950851610624⟩
def Oref : Prog := ⟨Q19Second.org (tRef 0),Q19Second.D*8192⟩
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
def Rref : Prog := ⟨922399300528638769086281334210398060264912,969773729787523602876821942164080815560161⟩
def Lref : Prog := ⟨2767197901585916307258844002631194180794738,2909321189362570808630465826492242446680483⟩
def Good (w : Nat) : Prop := w%4=2 ∨ w%8=1 ∨ w%16=11
theorem gapTwo (r : Nat) (good : r%4=2 ∨ r%8=1 ∨ r%16=11) :
    Converges (3*r+2) → Converges r := by
  rcases good with h|h|h
  · have H := shift_meet ⟨8,12⟩ 2 ⟨2,4⟩ 2 (by decide +kernel) (r/4)
    dsimp [Prog.at] at H
    have e : 2+4*(r/4)=r := by omega
    have e' : 8+12*(r/4)=3*r+2 := by omega
    rwa [e,e'] at H
  · have H := shift_meet ⟨5,24⟩ 3 ⟨1,8⟩ 3 (by decide +kernel) (r/8)
    dsimp [Prog.at] at H
    have e : 1+8*(r/8)=r := by omega
    have e' : 5+24*(r/8)=3*r+2 := by omega
    rwa [e,e'] at H
  · have H := shift_meet ⟨35,48⟩ 4 ⟨11,16⟩ 4 (by decide +kernel) (r/16)
    dsimp [Prog.at] at H
    have e : 11+16*(r/16)=r := by omega
    have e' : 35+48*(r/16)=3*r+2 := by omega
    rwa [e,e'] at H
theorem bridge (w : Nat) (good : Good w) (get : Get (Q19Second.org (tRef w))) :
    Converges (Q19Second.z.at (tRef w)) → Converges (Q19Second.highZ.at (tRef w)) := by
  have H0 := shift_meet Zref 13 Lref 0 (by decide +kernel) w
  have H1 := shift_meet Rref 0 (xp S0) 21 (by decide +kernel) w
  have H2 := shift_meet (yp S0) 21 (xp S1) 15 (by decide +kernel) w
  have H3 := shift_meet (yp S1) 15 (xp S2) 11 (by decide +kernel) w
  have H4 := shift_meet (yp S2) 11 Vref 13 (by decide +kernel) w
  rw [zRefAt] at H0
  rw [xp_at] at H1
  rw [yp_at,xp_at] at H2 H3
  rw [yp_at,vRefAt] at H4
  have eq : Lref.at w=3*Rref.at w+2 := by dsimp [Lref,Rref,Prog.at]; omega
  have g : Rref.at w%4=2 ∨ Rref.at w%8=1 ∨ Rref.at w%16=11 := by
    dsimp [Good] at good
    dsimp [Rref,Prog.at]
    rcases good with h|h|h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rw [eq] at H0
  exact fun H => H4 (paidS2 w get (H3 (paidS1 w get (H2 (paidS0 w get (H1 (gapTwo _ g (H0 H))))))))
theorem paid (v : Nat) (good : Good v) (get : Get (Q19Second.org (tRef v))) : Transfer (Q19Second.org (tRef v)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (tRef v)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (tRef v)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge v good get (L h)))
#print axioms gapTwo
#print axioms paid
#print axioms bridge
end RedV78GapTwoBank
