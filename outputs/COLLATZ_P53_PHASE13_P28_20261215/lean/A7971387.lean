import A7971917
import Base0A11855Network

namespace A7971387

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open CollatzResidualBase0Rank0Phase117
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A11OrderedRestoration (Admitted Pays Row1387 Row1917 Rows)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev Exterior : Prop := CollatzResidualBase0Rank0A111431.Outside A797Prelude.Later797

def a (q : Nat) := 1387+2048*q
def b (q : Nat) := 292+432*q

theorem books (q : Nat) :
    Path (X (a q)) 9 (659+972*q) 4 205 "OOEEEOOEE" ∧
    Path (X (b q)) 2 (659+972*q) 1 2 "EO" ∧
    Path (Y (a q)) 7 (Y (b q)) 3 49 "OEEOOEE" ∧
    Path (Y (b q)) 0 (Y (b q)) 0 0 "" := by
  refine ⟨?_,?_,?_,⟨rfl,rfl,rfl,rfl⟩⟩
  · have book : Path 4163 9 659 4 205 "OOEEEOOEE" := by unfold Path; decide +kernel
    rw [show X (a q)=4163+6144*q by unfold X a; omega]
    exact liftAffine (z:=12) book (by decide) (by decide) q
  · have book : Path 878 2 659 1 2 "EO" := by unfold Path; decide +kernel
    rw [show X (b q)=878+1296*q by unfold X b; omega]
    exact liftAffine (z:=324) book (by decide) (by decide) q
  · have book : Path 37469 7 7904 3 49 "OEEOOEE" := by unfold Path; decide +kernel
    rw [show Y (a q)=37469+55296*q by unfold Y a; omega]
    rw [show Y (b q)=7904+11664*q by unfold Y b; omega]
    exact liftAffine (z:=432) book (by decide) (by decide) q

theorem smaller (q : Nat) : b q < a q := by unfold b a; omega

theorem reachedRow25 (p : Nat) :
    b (2*p) = 4+288*(1+3*p) ∧
    912+55296*(1+3*p) = 48+96*(585+1728*p) ∧
    (12982027+25509168*(585+1728*p))%2048 =
      443+1024*(p%2) := by
  refine ⟨by unfold b; omega, by omega, by omega⟩

/-- Position of the admitted 1917 leaf in the 128/96 macro at q=90. -/
theorem macroControl :
    a 90=185707 ∧ b 90=4+288*136 ∧
    10368+629856*136=96*892404 ∧ 96*892404=128*669303 ∧
    96*669303=96+192*334651 ∧ 72+144*334651=24+96*501977 ∧
    1341+5184*501977=2602250109 ∧ Row1917 2602250109 := by
  unfold a b Row1917
  decide +kernel

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

private theorem transferViaB (q : Nat) (payB : Transfer (b q)) :
    Transfer (a q) := by
  obtain ⟨ax,bx,ay,byBook⟩ := books q
  intro hx
  exact (meeting byBook ay).mp (payB ((meeting ax bx).mp hx))

private theorem historicalExterior (rem : Exterior) :
    CollatzResidualBase0Rank0A111431.Outside A797Prelude.Rows797 :=
  A11OrderedRestoration.restrictOutside
    (fun _ h => h.elim (fun row => Or.inl (Or.inr row)) Or.inr) rem

private theorem qOrigin54 (q : Nat) : Base0K1L15.a q%54=9 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem a13_mod54 (s : Nat) : Base0Corte58Q12.a13 s%54=9 := by
  unfold Base0Corte58Q12.a13
  omega

private theorem a12_mod54 (s : Nat) : Base0Corte58Q12.a12 s%54=9 := by
  unfold Base0Corte58Q12.a12
  omega

private theorem aQ_mod54 (s : Nat) : Base0Corte58Q12.aQ s%54=9 := by
  unfold Base0Corte58Q12.aQ
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

theorem priorNo54 (i : Nat)
    (odd : i%2=1) (eligible : Eligible0 i) (no15 : i%32≠15)
    (direct : ¬Base0Direct27.Direct i) (no45 : i%196608≠45)
    (no103 : i%128≠103) (no54 : i%54≠9)
    (no58 : ¬Base0Corte58Q12.Removed58 i) :
    CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := by
  refine ⟨odd,eligible,no15,direct,noCylinder45 no45,no103,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨q,_,rfl⟩
    exact no54 (by unfold Base0K1FirstCut.a; omega)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0K1Q0.a; omega)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0K1Q3.a; omega)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0K1Q6.a; omega)
  · rintro ⟨q,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; unfold Base0K1Direct17.a Base0K1FirstCut.a; omega)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; unfold Base0K1L15Odds.a; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no54 (by rw [eq]; exact qOrigin54 q)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0K1Q9.a; omega)
  · rintro ⟨z,rfl⟩
    exact no54 (by unfold Base0Reserve15.a; omega)
  · exact no58
  · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact no54 (a13_mod54 j)
    · exact no54 (a12_mod54 j)
  · rintro ⟨z,rfl,_⟩
    exact no54 (aQ_mod54 z)
  · rintro ⟨n,rfl⟩
    exact no54 (by unfold Base0Q12H4RPos.a; omega)
  · rintro ⟨j,_,_,_,eq,_,_,_,_⟩
    exact no54 (by rw [eq]; unfold Base0Q12H3_52.a; omega)
  · intro p eq
    exact no54 (by rw [eq]; unfold Base0Lift59Direct.a59; simp only [Nat.reducePow]; omega)
  · intro n eq
    exact no54 (by rw [eq]; unfold Base0Lift1Direct.a1; omega)
  · rintro ⟨n,eq⟩
    exact no54 (by rw [eq]; unfold CollatzResidualBase0Rank0Phase63.a; omega)
  · rintro ⟨n,eq⟩
    exact no54 (by rw [eq]; unfold CollatzResidualBase0Rank0Phase117.a; omega)

/-- The macro at q=90 reaches a live 1917 obligation in this exterior. -/
theorem macroControlAdmitted : Admitted 2602250109 := by
  have eligible : Eligible0 2602250109 := by
    refine ⟨by decide, by decide, ?_⟩
    rintro (⟨c,k,d,eq,_,_⟩ | ⟨c,k,d,eq,book,_⟩)
    · omega
    · have book' : 81*c+25=32*(4^k*d) := by simpa [Nat.mul_assoc] using book
      omega
  have direct : ¬ Base0Direct27.Direct 2602250109 := by
    generalize eq : 2602250109 = i
    rintro ⟨s,rev,h,c,pre,_,_,_⟩
    cases pre <;> omega
  have no58 : ¬Base0Corte58Q12.Removed58 2602250109 := by
    intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  have favorable : ¬CollatzResidualBase0Rank0A11Favorable.Removed 2602250109 := by
    generalize eq : 2602250109 = i
    rintro ⟨_,_,s,h,u,bank,entry,_,phase⟩
    cases bank <;> unfold A11Favorable.a at eq <;> try omega
    have entry' : 2778867672=2^h*u := by omega
    have small : h<4 := by
      by_cases good : h<4
      · exact good
      · have factor : 2^h*u=16*(2^(h-4)*u) := by
          calc
            2^h*u = 2^(4+(h-4))*u := congrArg (fun k : Nat => 2^k*u) (by omega)
            _ = 16*(2^(h-4)*u) := by rw [Nat.pow_add, Nat.mul_assoc]
        rw [factor] at entry'
        omega
    have branches : h=0 ∨ h=1 ∨ h=2 ∨ h=3 := by omega
    rcases branches with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reducePow] at entry' phase <;> omega
  exact ⟨priorNo54 _ (by decide) eligible (by decide) direct (by decide)
    (by decide) (by decide) no58, favorable, by decide, by decide, by decide,
    fun hit => (by decide : 2602250109%2048≠1563) (A1563R38.support hit)⟩

theorem macroControlPaid (rem : Exterior) : Transfer 2602250109 := by
  obtain ⟨prior,favorable,no443,no205,no343,no38⟩ := macroControlAdmitted
  exact rem _ prior favorable no443 no205 no343 no38
    (by unfold A797Prelude.Later797 A797Prelude.Phase797 Row1387; decide)

/-- Admit each source outside 9 mod 54 against the cuts of the actual exterior. -/
theorem payOuterNo54 (rem : Exterior) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (no54 : i%54≠9)
    (reserve : i%8192≠8191) (no15 : i%32≠15)
    (no45 : i%196608≠45) (no103 : i%128≠103)
    (no443 : i%2048≠443) (no205 : i%256≠205)
    (no343 : i%512≠343)
    (no17Or58 : i%32≠17 ∨ ¬Base0Corte58Q12.Removed58 i)
    (no1387 : i%2048≠1387) (no1563 : i%2048≠1563)
    (no797 : i%2048≠797) : Transfer i := by
  have no58 : ¬Base0Corte58Q12.Removed58 i := by
    rcases no17Or58 with no17 | no58
    · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
    · exact no58
  by_cases neighbor : Fusion701Pruned.NeighborGuard i
  · rcases neighbor with ⟨c,k,d,eq,book,phase⟩ | ⟨c,k,d,eq,book,phase⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable c k d book phase).mp
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases favorable : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved favorable
  have eligible : Eligible0 i := by
    refine ⟨?_,?_,neighbor⟩
    · rintro ⟨k,eq⟩
      clear rem odd no54 reserve no15 no45 no103 no443 no205 no343
        neighbor direct favorable
      omega
    · rintro ⟨k,eq⟩
      clear rem odd ternary no54 no15 no45 no103 no443 no205 no343
        neighbor direct favorable
      omega
  have noR38 : ¬A1563R38.Hit i := fun hit => no1563 (A1563R38.support hit)
  exact rem i (priorNo54 i odd eligible no15 direct no45 no103 no54 no58)
    favorable no443 no205 no343 noR38
    (by unfold A797Prelude.Later797 A797Prelude.Phase797 Row1387; omega)

private theorem payHistoricalSource (rem : Exterior) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (no54 : i%54≠9)
    (reserve : i%8192≠8191) (no15 : i%32≠15) (no17 : i%32≠17)
    (no45 : i%196608≠45) (no103 : i%128≠103)
    (no443 : i%2048≠443) (no205 : i%256≠205) (no343 : i%512≠343)
    (no1387 : i%2048≠1387) (no1563 : i%2048≠1563)
    (no797 : i%2048≠797) : Transfer i :=
  payOuterNo54 rem i odd ternary no54 reserve no15 no45 no103 no443 no205
    no343 (Or.inl no17) no1387 no1563 no797

private theorem transfer1 (rem : Exterior) (j : Nat) : Transfer (CollatzResidualBase0Rank0Phase117.a (1+4*j)) := by
  rw [show CollatzResidualBase0Rank0Phase117.a (1+4*j)=rowA1 j by unfold CollatzResidualBase0Rank0Phase117.a rowA1; omega]
  intro hx
  have p1 : Transfer (u1_1 j) := by
    apply payHistoricalSource rem <;> unfold u1_1 <;> omega
  have h1 := p1 ((meeting (r1_0L j) (r1_0R j)).mp hx)
  exact (meeting (r1_1L j) (r1_1R j)).mp h1


private theorem transfer3 (rem : Exterior) (j : Nat) : Transfer (CollatzResidualBase0Rank0Phase117.a (3+32*j)) := by
  rw [show CollatzResidualBase0Rank0Phase117.a (3+32*j)=a3 j by unfold CollatzResidualBase0Rank0Phase117.a a3; omega]
  intro hx
  have p1 : Transfer (u3_1 j) := by
    apply payHistoricalSource rem <;> unfold u3_1 <;> omega
  have h1 := p1 ((meeting (r3_0L j) (r3_0R j)).mp hx)
  have p2 : Transfer (u3_2 j) := by
    apply payHistoricalSource rem <;> unfold u3_2 <;> omega
  have h2 := p2 ((meeting (r3_1L j) (r3_1R j)).mp h1)
  have p3 : Transfer (u3_3 j) := by
    apply payHistoricalSource rem <;> unfold u3_3 <;> omega
  have h3 := p3 ((meeting (r3_2L j) (r3_2R j)).mp h2)
  exact (meeting (r3_3L j) (r3_3R j)).mp h3


private theorem transfer19 (rem : Exterior) (j : Nat) : Transfer (CollatzResidualBase0Rank0Phase117.a (19+32*j)) := by
  rw [show CollatzResidualBase0Rank0Phase117.a (19+32*j)=a19 j by unfold CollatzResidualBase0Rank0Phase117.a a19; omega]
  intro hx
  have p1 : Transfer (u19_1 j) := by
    apply payHistoricalSource rem <;> unfold u19_1 <;> omega
  have h1 := p1 ((meeting (r19_0L j) (r19_0R j)).mp hx)
  have p2 : Transfer (u19_2 j) := by
    apply payHistoricalSource rem <;> unfold u19_2 <;> omega
  have h2 := p2 ((meeting (r19_1L j) (r19_1R j)).mp h1)
  exact (meeting (r19_2L j) (r19_2R j)).mp h2


private theorem transfer7 (rem : Exterior) (j : Nat) : Transfer (CollatzResidualBase0Rank0Phase117.a (7+16*j)) := by
  rw [show CollatzResidualBase0Rank0Phase117.a (7+16*j)=a7 j by unfold CollatzResidualBase0Rank0Phase117.a a7; omega]
  intro hx
  have p1 : Transfer (u7_1 j) := by
    apply payHistoricalSource rem <;> unfold u7_1 <;> omega
  have h1 := p1 ((meeting (r7_0L j) (r7_0R j)).mp hx)
  exact (meeting (r7_1L j) (r7_1R j)).mp h1


private theorem transfer11 (rem : Exterior) (j : Nat) : Transfer (CollatzResidualBase0Rank0Phase117.a (11+16*j)) := by
  rw [show CollatzResidualBase0Rank0Phase117.a (11+16*j)=a11 j by unfold CollatzResidualBase0Rank0Phase117.a a11; omega]
  intro hx
  have p1 : Transfer (u11_1 j) := by
    apply payHistoricalSource rem <;> unfold u11_1 <;> omega
  have h1 := p1 ((meeting (r11_0L j) (r11_0R j)).mp hx)
  have p2 : Transfer (u11_2 j) := by
    apply payHistoricalSource rem <;> unfold u11_2 <;> omega
  have h2 := p2 ((meeting (r11_1L j) (r11_1R j)).mp h1)
  have p3 : Transfer (u11_3 j) := by
    apply payHistoricalSource rem <;> unfold u11_3 <;> omega
  have h3 := p3 ((meeting (r11_2L j) (r11_2R j)).mp h2)
  have p4 : Transfer (u11_4 j) := by
    apply payHistoricalSource rem <;> unfold u11_4 <;> omega
  have h4 := p4 ((meeting (r11_3L j) (r11_3R j)).mp h3)
  have p5 : Transfer (u11_5 j) := by
    apply payHistoricalSource rem <;> unfold u11_5 <;> omega
  have h5 := p5 ((meeting (r11_4L j) (r11_4R j)).mp h4)
  have p6 : Transfer (u11_6 j) := by
    apply payHistoricalSource rem <;> unfold u11_6 <;> omega
  have h6 := p6 ((meeting (r11_5L j) (r11_5R j)).mp h5)
  have p7 : Transfer (u11_7 j) := by
    apply payHistoricalSource rem <;> unfold u11_7 <;> omega
  have h7 := p7 ((meeting (r11_6L j) (r11_6R j)).mp h6)
  exact (meeting (r11_7L j) (r11_7R j)).mp h7


private theorem transfer15 (rem : Exterior) (j : Nat) : Transfer (CollatzResidualBase0Rank0Phase117.a (15+16*j)) := by
  rw [show CollatzResidualBase0Rank0Phase117.a (15+16*j)=a15 j by unfold CollatzResidualBase0Rank0Phase117.a a15; omega]
  intro hx
  have p1 : Transfer (u15_1 j) := by
    apply payHistoricalSource rem <;> unfold u15_1 <;> omega
  have h1 := p1 ((meeting (r15_0L j) (r15_0R j)).mp hx)
  have p2 : Transfer (u15_2 j) := by
    apply payHistoricalSource rem <;> unfold u15_2 <;> omega
  have h2 := p2 ((meeting (r15_1L j) (r15_1R j)).mp h1)
  have p3 : Transfer (u15_3 j) := by
    apply payHistoricalSource rem <;> unfold u15_3 <;> omega
  have h3 := p3 ((meeting (r15_2L j) (r15_2R j)).mp h2)
  have p4 : Transfer (u15_4 j) := by
    apply payHistoricalSource rem <;> unfold u15_4 <;> omega
  have h4 := p4 ((meeting (r15_3L j) (r15_3R j)).mp h3)
  have p5 : Transfer (u15_5 j) := by
    apply payHistoricalSource rem <;> unfold u15_5 <;> omega
  have h5 := p5 ((meeting (r15_4L j) (r15_4R j)).mp h4)
  have p6 : Transfer (u15_6 j) := by
    apply payHistoricalSource rem <;> unfold u15_6 <;> omega
  have h6 := p6 ((meeting (r15_5L j) (r15_5R j)).mp h5)
  have p7 : Transfer (u15_7 j) := by
    apply payHistoricalSource rem <;> unfold u15_7 <;> omega
  have h7 := p7 ((meeting (r15_6L j) (r15_6R j)).mp h6)
  have p8 : Transfer (u15_8 j) := by
    apply payHistoricalSource rem <;> unfold u15_8 <;> omega
  have h8 := p8 ((meeting (r15_7L j) (r15_7R j)).mp h7)
  have p9 : Transfer (u15_9 j) := by
    apply payHistoricalSource rem <;> unfold u15_9 <;> omega
  have h9 := p9 ((meeting (r15_8L j) (r15_8R j)).mp h8)
  have p10 : Transfer (u15_10 j) := by
    apply payHistoricalSource rem <;> unfold u15_10 <;> omega
  have h10 := p10 ((meeting (r15_9L j) (r15_9R j)).mp h9)
  exact (meeting (r15_10L j) (r15_10R j)).mp h10


private theorem transferFamily (rem : Exterior) (n : Nat) : Transfer (CollatzResidualBase0Rank0Phase117.a n) := by
  have phases : n%2=0 ∨ n%4=1 ∨ n%32=3 ∨ n%32=19 ∨
      n%16=7 ∨ n%16=11 ∨ n%16=15 := by omega
  rcases phases with h | h | h | h | h | h | h
  · rw [show n=0+2*(n/2) by omega]
    rw [show CollatzResidualBase0Rank0Phase117.a (0+2*(n/2)) =
      CollatzResidualBase0Rank0Phase117.a0 (n/2) by
        unfold CollatzResidualBase0Rank0Phase117.a CollatzResidualBase0Rank0Phase117.a0; omega]
    exact A7971917.transfer117Even (historicalExterior rem) (n/2)
  · rw [show n=1+4*(n/4) by omega]
    exact transfer1 rem (n/4)
  · rw [show n=3+32*(n/32) by omega]
    exact transfer3 rem (n/32)
  · rw [show n=19+32*(n/32) by omega]
    exact transfer19 rem (n/32)
  · rw [show n=7+16*(n/16) by omega]
    exact transfer7 rem (n/16)
  · rw [show n=11+16*(n/16) by omega]
    exact transfer11 rem (n/16)
  · rw [show n=15+16*(n/16) by omega]
    exact transfer15 rem (n/16)


/-- Full 9 mod 54 transport with the later cuts excluded at each source. -/
theorem transfer9 (rem : Exterior) (n : Nat) :
    Transfer (9+54*n) := by
  have phases : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases phases with h | h | h
  · rw [show 9+54*n=Base0Lift1Direct.a1 (n/3) by
      unfold Base0Lift1Direct.a1; omega]
    exact A7971917.transferLift1 (historicalExterior rem) (n/3)
  · rw [show 9+54*n=CollatzResidualBase0Rank0Phase63.a (n/3) by
      unfold CollatzResidualBase0Rank0Phase63.a; omega]
    exact A7971917.transfer63 (historicalExterior rem) (n/3)
  · rw [show 9+54*n=CollatzResidualBase0Rank0Phase117.a (n/3) by
      unfold CollatzResidualBase0Rank0Phase117.a; omega]
    exact transferFamily rem (n/3)

theorem pay58 (rem : Exterior) (s : Nat) :
    Transfer (Base0Corte58Q12.a58 s) := by
  have pb : Transfer (Base0Corte58Q12.b58 s) := by
    apply payOuterNo54 rem
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · exact Or.inl (by unfold Base0Corte58Q12.b58; omega)
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
    · unfold Base0Corte58Q12.b58; omega
  intro hx
  have hbX := (meeting (Base0Corte58Q12.c58_0_0 s)
    (Base0Corte58Q12.c58_0_1 s)).mp hx
  exact (meeting (Base0Corte58Q12.c58_1_0 s)
    (Base0Corte58Q12.c58_1_1 s)).mp (pb hbX)

theorem pay443 (rem : Exterior) (q : Nat)
    (ternary : Base0A11443.a q%3≠2) : Transfer (Base0A11443.a q) := by
  apply Base0A11443.transferViaB q
  by_cases nine : Base0A11443.b q%54=9
  · have eq : Base0A11443.b q=9+54*(Base0A11443.b q/54) := by omega
    rw [eq]
    exact transfer9 rem _
  apply payOuterNo54 rem
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.a Base0A11443.b at *; omega
  · exact nine
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · exact Or.inl (by unfold Base0A11443.b; omega)
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega
  · unfold Base0A11443.b; omega

theorem pay205 (rem : Exterior) (q : Nat) :
    Transfer (Base0A11Cut205.a q) := by
  apply Base0A11Cut205.transferViaB q
  apply payOuterNo54 rem <;> unfold Base0A11Cut205.b <;> omega

theorem pay103 (rem : Exterior) (q : Nat)
    (ternary : CollatzResidualBase0Rank0Phase103.a q%3≠2)
    (reserve : CollatzResidualBase0Rank0Phase103.a q%8192≠8191) :
    Transfer (CollatzResidualBase0Rank0Phase103.a q) := by
  have pb : Transfer (CollatzResidualBase0Rank0Phase103.b q) := by
    by_cases nine : CollatzResidualBase0Rank0Phase103.b q%54=9
    · have eq : CollatzResidualBase0Rank0Phase103.b q=
          9+54*(CollatzResidualBase0Rank0Phase103.b q/54) := by omega
      rw [eq]
      exact transfer9 rem _
    apply payOuterNo54 rem
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.a CollatzResidualBase0Rank0Phase103.b at *
      omega
    · exact nine
    · unfold CollatzResidualBase0Rank0Phase103.a CollatzResidualBase0Rank0Phase103.b at *
      omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · exact Or.inl (by unfold CollatzResidualBase0Rank0Phase103.b; omega)
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
    · unfold CollatzResidualBase0Rank0Phase103.b; omega
  intro hx
  have hbX := (pathConv (CollatzResidualBase0Rank0Phase103.bX q)).mpr
    ((pathConv (CollatzResidualBase0Rank0Phase103.aX q)).mp hx)
  have hbY := pb hbX
  exact (pathConv (CollatzResidualBase0Rank0Phase103.aY q)).mpr
    ((pathConv (CollatzResidualBase0Rank0Phase103.bY q)).mp hbY)

/-- Total odd-leaf consumer on this audited support; prior sectors are paid by
    their physical source books, and the 343 cut never funds itself. -/
theorem payOdd (rem : Exterior) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (reserve : i%8192≠8191)
    (no15 : i%32≠15) (no45 : i%196608≠45)
    (no343 : i%512≠343) (no1387 : i%2048≠1387)
    (no1563 : i%2048≠1563) (no797 : i%2048≠797) : Transfer i := by
  by_cases nine : i%54=9
  · have eq : i=9+54*(i/54) := by omega
    rw [eq]
    exact transfer9 rem _
  by_cases old103 : i%128=103
  · have eq : i=CollatzResidualBase0Rank0Phase103.a (i/128) := by
      unfold CollatzResidualBase0Rank0Phase103.a; omega
    rw [eq]
    exact pay103 rem _ (eq ▸ ternary) (eq ▸ reserve)
  by_cases old443 : i%2048=443
  · have eq : i=Base0A11443.a (i/2048) := by unfold Base0A11443.a; omega
    rw [eq]
    exact pay443 rem _ (eq ▸ ternary)
  by_cases old205 : i%256=205
  · have eq : i=Base0A11Cut205.a (i/256) := by unfold Base0A11Cut205.a; omega
    rw [eq]
    exact pay205 rem _
  by_cases old58 : Base0Corte58Q12.Removed58 i
  · rcases old58 with ⟨s,_,eq⟩
    rw [eq]
    exact pay58 rem s
  exact payOuterNo54 rem i odd ternary nine reserve no15 no45 old103
    old443 old205 no343 (Or.inr old58) no1387 no1563 no797

theorem payRow0 (rem : Exterior) (j : Nat) :
    Transfer (12+96*j) := by
  have p0 : Transfer (9+72*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (103+768*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (465+3456*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (8383+62208*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (134139+995328*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (238425+1769472*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (5587+41472*j) := by
    apply payOdd rem <;> omega
  have p7 : Transfer (309+2304*j) := by
    apply payOdd rem <;> omega
  have p8 : Transfer (3303+24576*j) := by
    apply payOdd rem <;> omega
  exact Base0A11855Network.row0 j p0 p1 p2 p3 p4 p5 p6 p7 p8

theorem payRow1 (rem : Exterior) (j : Nat) :
    Transfer (24+96*j) := by
  have p0 : Transfer (49+192*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (172005+663552*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (21499+82944*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (6361+24576*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (50893+196608*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (1341+5184*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (25441+98304*j) := by
    apply payOdd rem <;> omega
  have p7 : Transfer (128797+497664*j) := by
    apply payOdd rem <;> omega
  have p8 : Transfer (76323+294912*j) := by
    apply payOdd rem <;> omega
  exact Base0A11855Network.row1 j p0 p1 p2 p3 p4 p5 p6 p7 p8

theorem payRow2 (rem : Exterior) (j : Nat) :
    Transfer (40+96*j) := by
  have p0 : Transfer (81+192*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (188389+442368*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (23547+55296*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (31389+73728*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (41851+98304*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (20923+49152*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (41817+98304*j) := by
    apply payOdd rem <;> omega
  have p7 : Transfer (979+2304*j) := by
    apply payOdd rem <;> omega
  exact Base0A11855Network.row2 j p0 p1 p2 p3 p4 p5 p6 p7

theorem payRow3 (rem : Exterior) (j : Nat) :
    Transfer (52+96*j) := by
  have p0 : Transfer (2545+4608*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (20365+36864*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (183291+331776*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (40725+73728*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (7635+13824*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (211+384*j) := by
    apply payOdd rem <;> omega
  exact Base0A11855Network.row3 j p0 p1 p2 p3 p4 p5

theorem payRow5 (rem : Exterior) (j : Nat) :
    Transfer (84+96*j) := by
  have p0 : Transfer (4081+4608*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (32653+36864*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (293883+331776*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (65301+73728*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (12243+13824*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (339+384*j) := by
    apply payOdd rem <;> omega
  exact Base0A11855Network.row5 j p0 p1 p2 p3 p4 p5

theorem payRow6 (rem : Exterior) (j : Nat) :
    Transfer (88+96*j) := by
  have p0 : Transfer (177+192*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (614373+663552*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (76795+82944*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (68253+73728*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (91003+98304*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (45499+49152*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (90969+98304*j) := by
    apply payOdd rem <;> omega
  have p7 : Transfer (2131+2304*j) := by
    apply payOdd rem <;> omega
  exact Base0A11855Network.row6 j p0 p1 p2 p3 p4 p5 p6 p7

theorem payRow7 (rem : Exterior) (j : Nat) :
    Transfer (72+96*j) := by
  have p0 : Transfer (145+192*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (335845+442368*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (41979+55296*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (3496+4608*j) := by
    rw [show 3496+4608*j=40+96*(36+48*j) by omega]
    exact payRow2 rem (36+48*j)
  have p4 : Transfer (149176+196608*j) := by
    rw [show 149176+196608*j=88+96*(1553+2048*j) by omega]
    exact payRow6 rem (1553+2048*j)
  have p5 : Transfer (223764+294912*j) := by
    rw [show 223764+294912*j=84+96*(2330+3072*j) by omega]
    exact payRow5 rem (2330+3072*j)
  have p6 : Transfer (37293+49152*j) := by
    apply payOdd rem <;> omega
  have p7 : Transfer (167821+221184*j) := by
    apply payOdd rem <;> omega
  have p8 : Transfer (1510395+1990656*j) := by
    apply payOdd rem <;> omega
  have p9 : Transfer (15732+20736*j) := by
    rw [show 15732+20736*j=84+96*(163+216*j) by omega]
    exact payRow5 rem (163+216*j)
  have p10 : Transfer (1747+2304*j) := by
    apply payOdd rem <;> omega
  exact Base0A11855Network.row7 j p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10

theorem payRow14 (rem : Exterior) (j : Nat) :
    Transfer (60+288*j) := by
  have p0 : Transfer (121+576*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (2920+13824*j) := by
    rw [show 2920+13824*j=40+96*(30+144*j) by omega]
    exact payRow2 rem (30+144*j)
  have p2 : Transfer (2595+12288*j) := by
    apply payOdd rem <;> omega
  exact Base0A11855Network.row14 j p0 p1 p2

theorem payRow17 (rem : Exterior) (j : Nat) :
    Transfer (672+768*j) := by
  have p0 : Transfer (504+576*j) := by
    rw [show 504+576*j=24+96*(5+6*j) by omega]
    exact payRow1 rem (5+6*j)
  have p1 : Transfer (1550808+1769472*j) := by
    rw [show 1550808+1769472*j=24+96*(16154+18432*j) by omega]
    exact payRow1 rem (16154+18432*j)
  have p2 : Transfer (129228+147456*j) := by
    rw [show 129228+147456*j=12+96*(1346+1536*j) by omega]
    exact payRow0 rem (1346+1536*j)
  exact Base0A11855Network.row17 j p0 p1 p2

theorem payRow18 (rem : Exterior) (j : Nat) :
    Transfer (96+192*j) := by
  have p0 : Transfer (72+144*j) := by
    by_cases parity : j%2=0
    · rw [show 72+144*j=72+96*(3*(j/2)) by omega]
      exact payRow7 rem (3*(j/2))
    · rw [show 72+144*j=24+96*(2+3*(j/2)) by omega]
      exact payRow1 rem (2+3*(j/2))
  have p1 : Transfer (775+1536*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (9304+18432*j) := by
    rw [show 9304+18432*j=88+96*(96+192*j) by omega]
    exact payRow6 rem (96+192*j)
  have p3 : Transfer (12405+24576*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (111651+221184*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (2679640+5308416*j) := by
    rw [show 2679640+5308416*j=88+96*(27912+55296*j) by omega]
    exact payRow6 rem (27912+55296*j)
  have p6 : Transfer (4521888+8957952*j) := by
    rw [show 4521888+8957952*j=672+768*(5887+11664*j) by omega]
    exact payRow17 rem (5887+11664*j)
  have p7 : Transfer (6351732+12582912*j) := by
    rw [show 6351732+12582912*j=84+96*(66163+131072*j) by omega]
    exact payRow5 rem (66163+131072*j)
  exact Base0A11855Network.row18 j p0 p1 p2 p3 p4 p5 p6 p7

theorem payRow19 (rem : Exterior) (j : Nat) :
    Transfer (432+864*j) := by
  have p0 : Transfer (865+1728*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (6925+13824*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (3151960+6291456*j) := by
    rw [show 3151960+6291456*j=88+96*(32832+65536*j) by omega]
    exact payRow6 rem (32832+65536*j)
  exact Base0A11855Network.row19 j p0 p1 p2

theorem payRow20 (rem : Exterior) (j : Nat) :
    Transfer (192+1152*j) := by
  have p0 : Transfer (385+2304*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (32917+196608*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (32904+196608*j) := by
    rw [show 32904+196608*j=72+96*(342+2048*j) by omega]
    exact payRow7 rem (342+2048*j)
  have p3 : Transfer (20821+124416*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (197416+1179648*j) := by
    rw [show 197416+1179648*j=40+96*(2056+12288*j) by omega]
    exact payRow2 rem (2056+12288*j)
  have p5 : Transfer (296124+1769472*j) := by
    rw [show 296124+1769472*j=60+288*(1028+6144*j) by omega]
    exact payRow14 rem (1028+6144*j)
  have p6 : Transfer (107937765+644972544*j) := by
    apply payOdd rem <;> omega
  have p7 : Transfer (1078160244+6442450944*j) := by
    rw [show 1078160244+6442450944*j=84+96*(11230835+67108864*j) by omega]
    exact payRow5 rem (11230835+67108864*j)
  exact Base0A11855Network.row20 j p0 p1 p2 p3 p4 p5 p6 p7

theorem payRow21 (rem : Exterior) (j : Nat) :
    Transfer (576+1152*j) := by
  have p0 : Transfer (432+864*j) := by
    rw [show 432+864*j=432+864*(0+1*j) by omega]
    exact payRow19 rem (0+1*j)
  have p1 : Transfer (2307+4608*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (13845+27648*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (24609+49152*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (590632+1179648*j) := by
    rw [show 590632+1179648*j=40+96*(6152+12288*j) by omega]
    exact payRow2 rem (6152+12288*j)
  have p5 : Transfer (1453178853+2902376448*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (204353275+408146688*j) := by
    apply payOdd rem <;> omega
  have p7 : Transfer (3269652411+6530347008*j) := by
    apply payOdd rem <;> omega
  have p8 : Transfer (39235828939+78364164096*j) := by
    apply payOdd rem <;> omega
  have p9 : Transfer (2383576608096+4760622968832*j) := by
    rw [show 2383576608096+4760622968832*j=96+192*(12414461500+24794911296*j) by omega]
    exact payRow18 rem (12414461500+24794911296*j)
  have p10 : Transfer (422791622847348+844424930131968*j) := by
    rw [show 422791622847348+844424930131968*j=84+96*(4404079404659+8796093022208*j) by omega]
    exact payRow5 rem (4404079404659+8796093022208*j)
  exact Base0A11855Network.row21 j p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10

theorem payRow22 (rem : Exterior) (j : Nat) :
    Transfer (960+1152*j) := by
  have p0 : Transfer (1921+2304*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (163989+196608*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (40993+49152*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (983848+1179648*j) := by
    rw [show 983848+1179648*j=40+96*(10248+12288*j) by omega]
    exact payRow2 rem (10248+12288*j)
  have p4 : Transfer (1475772+1769472*j) := by
    rw [show 1475772+1769472*j=60+288*(5124+6144*j) by omega]
    exact payRow14 rem (5124+6144*j)
  have p5 : Transfer (537919461+644972544*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (5373127540+6442450944*j) := by
    rw [show 5373127540+6442450944*j=52+96*(55970078+67108864*j) by omega]
    exact payRow3 rem (55970078+67108864*j)
  exact Base0A11855Network.row22 j p0 p1 p2 p3 p4 p5 p6


theorem pay192mod384 (rem : Exterior) (j : Nat) :
    Transfer (192+384*j) := by
  by_cases zero : j%3=0
  · rw [show 192+384*j=192+1152*(j/3) by omega]
    exact payRow20 rem (j/3)
  by_cases one : j%3=1
  · rw [show 192+384*j=576+1152*(j/3) by omega]
    exact payRow21 rem (j/3)
  · rw [show 192+384*j=960+1152*(j/3) by omega]
    exact payRow22 rem (j/3)

theorem pay128 (rem : Exterior) (t : Nat) :
    Transfer (128*t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      simpa using Base0Rank1_128.transfer0
    have pb : Transfer (96*t) := by
      by_cases four : t%4=0
      · let q := 3*(t/4)
        have smaller : q<t := by dsimp [q]; omega
        have eq : 96*t=128*q := by dsimp [q]; omega
        rw [eq]
        exact ih q smaller
      · by_cases odd : t%2=1
        · rw [show 96*t=96+192*(t/2) by omega]
          exact payRow18 rem (t/2)
        · rw [show 96*t=192+384*(t/4) by omega]
          exact pay192mod384 rem (t/4)
    intro hx
    have hb : Converges (X (96*t)) := by
      have reached := (converges_shift (X (128*t)) 2).mpr hx
      rw [(Base0Rank1_128.highX t).1] at reached
      exact reached
    exact (meeting (Base0Rank1_128.highYb t)
      (Base0Rank1_128.highYa t)).mp (pb hb)

theorem payDiv96 (rem : Exterior) (i : Nat)
    (multiple : 96 ∣ i) : Transfer i := by
  obtain ⟨t,rfl⟩ := multiple
  by_cases four : t%4=0
  · rw [show 96*t=128*(3*(t/4)) by omega]
    exact pay128 rem (3*(t/4))
  · by_cases odd : t%2=1
    · rw [show 96*t=96+192*(t/2) by omega]
      exact payRow18 rem (t/2)
    · rw [show 96*t=192+384*(t/4) by omega]
      exact pay192mod384 rem (t/4)

theorem payRow25 (rem : Exterior) (p : Nat) :
    Transfer (48+96*(585+1728*p)) := by
  have p0 : Transfer (97+192*(585+1728*p)) := by
    rw [show 97+192*(585+1728*p)=112417+331776*p by omega]
    apply payOdd rem <;> omega
  have p1 : Transfer (781+1536*(585+1728*p)) := by
    rw [show 781+1536*(585+1728*p)=899341+2654208*p by omega]
    apply payOdd rem <;> omega
  have p2 : Transfer (100056+196608*(585+1728*p)) := by
    rw [show 100056+196608*(585+1728*p)=115115736+339738624*p by omega]
    rw [show 115115736+339738624*p=24+96*(1199122+3538944*p) by omega]
    exact payRow1 rem _
  have p3 : Transfer (72941541+143327232*(585+1728*p)) := by
    rw [show 72941541+143327232*(585+1728*p)=83919372261+247669456896*p by omega]
    apply payOdd rem <;> omega
  have p4 : Transfer (12982027+25509168*(585+1728*p)) := by
    rw [show 12982027+25509168*(585+1728*p)=14935845307+44079842304*p by omega]
    have phase := (reachedRow25 p).2.2
    rw [show 12982027+25509168*(585+1728*p)=14935845307+44079842304*p by omega] at phase
    by_cases even : p%2=0
    · have h443 : (14935845307+44079842304*p)%2048=443 := by omega
      rw [show 14935845307+44079842304*p = Base0A11443.a ((14935845307+44079842304*p)/2048) by
        unfold Base0A11443.a; omega]
      exact pay443 rem _ (by unfold Base0A11443.a; omega)
    · have h1467 : (14935845307+44079842304*p)%2048=1467 := by omega
      apply payOdd rem <;> omega
  have p5 : Transfer (553899849+1088391168*(585+1728*p)) := by
    rw [show 553899849+1088391168*(585+1728*p)=637262733129+1880739938304*p by omega]
    apply payOdd rem <;> omega
  have p6 : Transfer (839338847092+1649267441664*(585+1728*p)) := by
    rw [show 839338847092+1649267441664*(585+1728*p)=965660792220532+2849934139195392*p by omega]
    rw [show 965660792220532+2849934139195392*p=52+96*(10058966585630+29686813949952*p) by omega]
    exact payRow3 rem _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r48_96L0 (585+1728*p))
    (Base0Rank1Complete.r48_96R0 (585+1728*p))).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r48_96L1 (585+1728*p))
    (Base0Rank1Complete.r48_96R1 (585+1728*p))).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r48_96L2 (585+1728*p))
    (Base0Rank1Complete.r48_96R2 (585+1728*p))).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r48_96L3 (585+1728*p))
    (Base0Rank1Complete.r48_96R3 (585+1728*p))).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r48_96L4 (585+1728*p))
    (Base0Rank1Complete.r48_96R4 (585+1728*p))).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r48_96L5 (585+1728*p))
    (Base0Rank1Complete.r48_96R5 (585+1728*p))).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r48_96L6 (585+1728*p))
    (Base0Rank1Complete.r48_96R6 (585+1728*p))).mp h5)
  exact (meeting (Base0Rank1Complete.r48_96L7 (585+1728*p))
    (Base0Rank1Complete.r48_96R7 (585+1728*p))).mp h6

theorem payRow29 (rem : Exterior) (p : Nat) :
    Transfer (4+288*(1+3*p)) := by
  have p0 : Transfer (12+768*(1+3*p)) := by
    rw [show 12+768*(1+3*p)=780+2304*p by omega]
    rw [show 780+2304*p=12+96*(8+24*p) by omega]
    exact payRow0 rem _
  have p1 : Transfer (3256+196608*(1+3*p)) := by
    rw [show 3256+196608*(1+3*p)=199864+589824*p by omega]
    rw [show 199864+589824*p=88+96*(2081+6144*p) by omega]
    exact payRow6 rem _
  have p2 : Transfer (4884+294912*(1+3*p)) := by
    rw [show 4884+294912*(1+3*p)=299796+884736*p by omega]
    rw [show 299796+884736*p=84+96*(3122+9216*p) by omega]
    exact payRow5 rem _
  have p3 : Transfer (9768+589824*(1+3*p)) := by
    rw [show 9768+589824*(1+3*p)=599592+1769472*p by omega]
    rw [show 599592+1769472*p=72+96*(6245+18432*p) by omega]
    exact payRow7 rem _
  have p4 : Transfer (912+55296*(1+3*p)) := by
    rw [(reachedRow25 p).2.1]
    exact payRow25 rem p
  have p5 : Transfer (151+9216*(1+3*p)) := by
    rw [show 151+9216*(1+3*p)=9367+27648*p by omega]
    apply payOdd rem <;> omega
  have p6 : Transfer (6472+393216*(1+3*p)) := by
    rw [show 6472+393216*(1+3*p)=399688+1179648*p by omega]
    rw [show 399688+1179648*p=40+96*(4163+12288*p) by omega]
    exact payRow2 rem _
  have p7 : Transfer (10368+629856*(1+3*p)) := by
    rw [show 10368+629856*(1+3*p)=640224+1889568*p by omega]
    exact payDiv96 rem _ ⟨6669+19683*p, by omega⟩
  have p8 : Transfer (20736+1259712*(1+3*p)) := by
    rw [show 20736+1259712*(1+3*p)=1280448+3779136*p by omega]
    exact payDiv96 rem _ ⟨13338+39366*p, by omega⟩
  have p9 : Transfer (174763+10616832*(1+3*p)) := by
    rw [show 174763+10616832*(1+3*p)=10791595+31850496*p by omega]
    apply payOdd rem <;> omega
  have p10 : Transfer (93312+5668704*(1+3*p)) := by
    rw [show 93312+5668704*(1+3*p)=5762016+17006112*p by omega]
    exact payDiv96 rem _ ⟨60021+177147*p, by omega⟩
  have p11 : Transfer (1572867+95551488*(1+3*p)) := by
    rw [show 1572867+95551488*(1+3*p)=97124355+286654464*p by omega]
    apply payOdd rem <;> omega
  have p12 : Transfer (4718595+286654464*(1+3*p)) := by
    rw [show 4718595+286654464*(1+3*p)=291373059+859963392*p by omega]
    apply payOdd rem <;> omega
  have p13 : Transfer (14155779+859963392*(1+3*p)) := by
    rw [show 14155779+859963392*(1+3*p)=874119171+2579890176*p by omega]
    apply payOdd rem <;> omega
  have p14 : Transfer (42467331+2579890176*(1+3*p)) := by
    rw [show 42467331+2579890176*(1+3*p)=2622357507+7739670528*p by omega]
    apply payOdd rem <;> omega
  have p15 : Transfer (15116544+918330048*(1+3*p)) := by
    rw [show 15116544+918330048*(1+3*p)=933446592+2754990144*p by omega]
    exact payDiv96 rem _ ⟨9723402+28697814*p, by omega⟩
  have p16 : Transfer (424194300+25769803776*(1+3*p)) := by
    rw [show 424194300+25769803776*(1+3*p)=26193998076+77309411328*p by omega]
    rw [show 26193998076+77309411328*p=60+288*(90951382+268435456*p) by omega]
    exact payRow14 rem _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r4_288L0 (1+3*p))
    (Base0Rank1Complete.r4_288R0 (1+3*p))).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r4_288L1 (1+3*p))
    (Base0Rank1Complete.r4_288R1 (1+3*p))).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r4_288L2 (1+3*p))
    (Base0Rank1Complete.r4_288R2 (1+3*p))).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r4_288L3 (1+3*p))
    (Base0Rank1Complete.r4_288R3 (1+3*p))).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r4_288L4 (1+3*p))
    (Base0Rank1Complete.r4_288R4 (1+3*p))).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r4_288L5 (1+3*p))
    (Base0Rank1Complete.r4_288R5 (1+3*p))).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r4_288L6 (1+3*p))
    (Base0Rank1Complete.r4_288R6 (1+3*p))).mp h5)
  have h7 := p7 ((meeting (Base0Rank1Complete.r4_288L7 (1+3*p))
    (Base0Rank1Complete.r4_288R7 (1+3*p))).mp h6)
  have h8 := p8 ((meeting (Base0Rank1Complete.r4_288L8 (1+3*p))
    (Base0Rank1Complete.r4_288R8 (1+3*p))).mp h7)
  have h9 := p9 ((meeting (Base0Rank1Complete.r4_288L9 (1+3*p))
    (Base0Rank1Complete.r4_288R9 (1+3*p))).mp h8)
  have h10 := p10 ((meeting (Base0Rank1Complete.r4_288L10 (1+3*p))
    (Base0Rank1Complete.r4_288R10 (1+3*p))).mp h9)
  have h11 := p11 ((meeting (Base0Rank1Complete.r4_288L11 (1+3*p))
    (Base0Rank1Complete.r4_288R11 (1+3*p))).mp h10)
  have h12 := p12 ((meeting (Base0Rank1Complete.r4_288L12 (1+3*p))
    (Base0Rank1Complete.r4_288R12 (1+3*p))).mp h11)
  have h13 := p13 ((meeting (Base0Rank1Complete.r4_288L13 (1+3*p))
    (Base0Rank1Complete.r4_288R13 (1+3*p))).mp h12)
  have h14 := p14 ((meeting (Base0Rank1Complete.r4_288L14 (1+3*p))
    (Base0Rank1Complete.r4_288R14 (1+3*p))).mp h13)
  have h15 := p15 ((meeting (Base0Rank1Complete.r4_288L15 (1+3*p))
    (Base0Rank1Complete.r4_288R15 (1+3*p))).mp h14)
  have h16 := p16 ((meeting (Base0Rank1Complete.r4_288L16 (1+3*p))
    (Base0Rank1Complete.r4_288R16 (1+3*p))).mp h15)
  exact (meeting (Base0Rank1Complete.r4_288L17 (1+3*p))
    (Base0Rank1Complete.r4_288R17 (1+3*p))).mp h16

theorem pay1387 : Pays Exterior Row1387 := by
  intro rem i _ phase
  unfold Row1387 at phase
  rw [show i=a (i/2048) by unfold a; omega]
  apply transferViaB
  generalize i/2048 = q
  by_cases even : q%2=0
  · rw [show q=2*(q/2) by omega, (reachedRow25 (q/2)).1]
    exact payRow29 rem (q/2)
  · rw [show b q=52+96*(7+9*(q/2)) by unfold b; omega]
    exact payRow3 rem _

end A7971387
