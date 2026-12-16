import CollatzResidualBase0Rank0A11Favorable

namespace Base0A11443

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def a (q : Nat) := 443+2048*q
def b (q : Nat) := 221+1024*q

/-- The Phase117 exterior with only the new 443 sector removed. -/
def Remaining0 : Prop :=
  ∀ i, CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i →
    ¬CollatzResidualBase0Rank0A11Favorable.Removed i →
    i%2048≠443 → Transfer i

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem origin59_mod54 (j : Nat) : Base0Lift59Direct.a59 j%54=9 := by
  unfold Base0Lift59Direct.a59
  simp only [Nat.reducePow]
  omega

private theorem origin1_mod54 (j : Nat) : Base0Lift1Direct.a1 j%54=9 := by
  unfold Base0Lift1Direct.a1
  omega

private theorem origin63_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase63.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase63.a
  omega

private theorem origin117_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase117.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase117.a
  omega

/-- The complete set of 2048-residues of the admitted sources. -/
def SafePhase (i : Nat) : Prop :=
  i%2048=221 ∨ i%2048=1245 ∨ i%2048=1813 ∨ i%2048=277 ∨
  i%2048=789 ∨ i%2048=1301 ∨ i%2048=1035 ∨ i%2048=1491 ∨
  i%2048=2003 ∨ i%2048=467 ∨ i%2048=979 ∨ i%2048=1821 ∨
  i%2048=23 ∨ i%2048=1283 ∨ i%2048=739 ∨ i%2048=1475 ∨ i%2048=451

private theorem noRemoved {i : Nat} (phase : SafePhase i) :
    ¬CollatzResidualBase0Rank0A11Favorable.Removed i := by
  rintro ⟨_,_,s,h,u,row,_,_,_⟩
  unfold SafePhase at phase
  cases row <;> unfold A11Favorable.a at * <;> omega

private theorem safeControls {i : Nat} (phase : SafePhase i) :
    i%32≠15 ∧ i%32≠17 ∧ i%128≠103 ∧
    i%196608≠45 ∧ i%2048≠443 ∧ ¬8192 ∣ i+1 := by
  unfold SafePhase at phase
  rcases phase with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩ <;>
    (rintro ⟨k,eq⟩; omega)

private theorem paySource (rem : Remaining0) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (outside54 : i%54≠9)
    (phase : SafePhase i) : Transfer i := by
  rcases safeControls phase with ⟨no15,no17,no103,no45,no443,reserve⟩
  by_cases neighbor : Fusion701Pruned.NeighborGuard i
  · rcases neighbor with ⟨c,k,d,eq,book,ph⟩ | ⟨c,k,d,eq,book,ph⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable c k d book ph).mp
  have ternary' : ¬3 ∣ i+1 := by rintro ⟨k,eq⟩; omega
  have eligible : Eligible0 i := ⟨ternary',reserve,neighbor⟩
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · apply rem i ?_ (noRemoved phase) no443
    refine ⟨odd,eligible,no15,direct,noCylinder45 no45,no103,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
    · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
    · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
    · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
    · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
    · exact fun hit => no17 (Base0K1L15.removed_phase hit)
    · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
    · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
    · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
    · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
    · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
    · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
    · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
    · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
    · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
    · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
    · intro p eq; exact outside54 (eq.symm ▸ origin59_mod54 p)
    · intro n eq; exact outside54 (eq.symm ▸ origin1_mod54 n)
    · rintro ⟨n,eq⟩; exact outside54 (eq.symm ▸ origin63_mod54 n)
    · rintro ⟨n,eq⟩; exact outside54 (eq.symm ▸ origin117_mod54 n)

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem aX (q : Nat) :
    Path (X (a q)) 4 (749+3456*q) 2 5 "OOEE" := by
  have book : Path 1331 4 749 2 5 "OOEE" := by unfold Path; decide +kernel
  rw [show X (a q)=1331+6144*q by unfold X a; omega]
  exact liftAffine (z:=384) book (by decide) (by decide) q

theorem bX (q : Nat) :
    Path (X (b q)) 3 (749+3456*q) 2 7 "OEO" := by
  have book : Path 665 3 749 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show X (b q)=665+3072*q by unfold X b; omega]
  exact liftAffine (z:=384) book (by decide) (by decide) q

theorem aY (q : Nat) :
    Path (Y (a q)) 9 (632+2916*q) 3 97 "OEEOEEOEE" := by
  have book : Path 11981 9 632 3 97 "OEEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (a q)=11981+55296*q by unfold Y a; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) q

theorem bY (q : Nat) :
    Path (Y (b q)) 8 (632+2916*q) 3 143 "OOEEEEEO" := by
  have book : Path 5987 8 632 3 143 "OOEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (b q)=5987+27648*q by unfold Y b; omega]
  exact liftAffine (z:=108) book (by decide) (by decide) q

theorem transferViaB (q : Nat) (pb : Transfer (b q)) : Transfer (a q) := by
  intro hx
  have hb := (meeting (aX q) (bX q)).mp hx
  exact (meeting (bY q) (aY q)).mp (pb hb)

private theorem payLiftB (rem : Remaining0) (n : Nat) :
    Transfer (Base0Lift1Paths.b n) := by
  apply paySource rem <;> simp only [Base0Lift1Paths.b, SafePhase] <;> omega

private theorem payLiftC (rem : Remaining0) (n : Nat) :
    Transfer (Base0Lift1Paths.c n) := by
  apply paySource rem <;> simp only [Base0Lift1Paths.c, SafePhase] <;> omega

private theorem payLiftU (rem : Remaining0) (n : Nat) :
    Transfer (Base0Lift1Paths.u n) := by
  apply paySource rem <;> simp only [Base0Lift1Paths.u, SafePhase] <;> omega

theorem transferLift1 (rem : Remaining0) (n : Nat) :
    Transfer (Base0Lift1Direct.a1 n) := by
  have aEq : Base0Lift1Direct.a1 n=Base0Lift1Paths.a n := by
    unfold Base0Lift1Direct.a1 Base0Lift1Paths.a
    omega
  rw [aEq]
  intro hx
  have hb := payLiftB rem n ((meeting (Base0Lift1Paths.ax n) (Base0Lift1Paths.bx n)).mp hx)
  have hc := payLiftC rem n ((meeting (Base0Lift1Paths.byPath n) (Base0Lift1Paths.cx n)).mp hb)
  have hu := payLiftU rem n ((meeting (Base0Lift1Paths.cy n) (Base0Lift1Paths.ux n)).mp hc)
  exact (meeting (Base0Lift1Paths.uy n) (Base0Lift1Paths.ay n)).mp hu

private theorem pay63B (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.b j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase63.b, SafePhase] <;> omega

private theorem pay63First (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.cFirst j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase63.cFirst, SafePhase] <;> omega

private theorem pay63Second (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.cSecond j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase63.cSecond, SafePhase] <;> omega

private theorem pay63UFirst (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.uFirst j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase63.uFirst, SafePhase] <;> omega

private theorem pay63USecond (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.uSecond j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase63.uSecond, SafePhase] <;> omega

private theorem pay63UThird (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.uThird j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase63.uThird, SafePhase] <;> omega

private theorem transfer63C (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.c j) := by
  intro hx
  have h1 := pay63First rem j ((meeting
    (CollatzResidualBase0Rank0Phase63.cX12 j)
    (CollatzResidualBase0Rank0Phase63.cFirstX j)).mp hx)
  have h2 := pay63Second rem j ((meeting
    (CollatzResidualBase0Rank0Phase63.cFirstY j)
    (CollatzResidualBase0Rank0Phase63.cSecondX j)).mp h1)
  exact (meeting (CollatzResidualBase0Rank0Phase63.cSecondY j)
    (CollatzResidualBase0Rank0Phase63.cY12 j)).mp h2

private theorem transfer63UReentry (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.uReentry j) := by
  intro hx
  have h1 := pay63UFirst rem j ((meeting
    (CollatzResidualBase0Rank0Phase63.uReentryX j)
    (CollatzResidualBase0Rank0Phase63.uFirstX j)).mp hx)
  have h2 := pay63USecond rem j ((meeting
    (CollatzResidualBase0Rank0Phase63.uFirstY j)
    (CollatzResidualBase0Rank0Phase63.uSecondX j)).mp h1)
  have h3 := pay63UThird rem j ((meeting
    (CollatzResidualBase0Rank0Phase63.uSecondY j)
    (CollatzResidualBase0Rank0Phase63.uThirdX j)).mp h2)
  exact (meeting (CollatzResidualBase0Rank0Phase63.uThirdY j)
    (CollatzResidualBase0Rank0Phase63.uReentryY j)).mp h3

private theorem transfer63U (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.u j) := by
  by_cases reentry : j%9=4
  · have eq : CollatzResidualBase0Rank0Phase63.u j =
        CollatzResidualBase0Rank0Phase63.uReentry (j/9) := by
      unfold CollatzResidualBase0Rank0Phase63.u
        CollatzResidualBase0Rank0Phase63.uReentry
      omega
    rw [eq]
    exact transfer63UReentry rem (j/9)
  · apply paySource rem
    · unfold CollatzResidualBase0Rank0Phase63.u; omega
    · unfold CollatzResidualBase0Rank0Phase63.u; omega
    · exact fun h => reentry ((CollatzResidualBase0Rank0Phase63.reentry_iff j).mp h)
    · unfold CollatzResidualBase0Rank0Phase63.u SafePhase; omega

theorem transfer63 (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase63.a j) := by
  intro hx
  have hb := pay63B rem j ((meeting
    (CollatzResidualBase0Rank0Phase63.aX j)
    (CollatzResidualBase0Rank0Phase63.bX j)).mp hx)
  have hc := transfer63C rem j ((meeting
    (CollatzResidualBase0Rank0Phase63.bY j)
    (CollatzResidualBase0Rank0Phase63.cX j)).mp hb)
  have hu := transfer63U rem j ((meeting
    (CollatzResidualBase0Rank0Phase63.cYZero j)
    (CollatzResidualBase0Rank0Phase63.uX j)).mp hc)
  exact (meeting (CollatzResidualBase0Rank0Phase63.uY j)
    (CollatzResidualBase0Rank0Phase63.aY j)).mp hu

private theorem pay117_1 (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase117.u0_1 j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase117.u0_1, SafePhase] <;> omega

private theorem pay117_2 (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase117.u0_2 j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase117.u0_2, SafePhase] <;> omega

private theorem pay117_3 (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase117.u0_3 j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase117.u0_3, SafePhase] <;> omega

private theorem pay117_4 (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase117.u0_4 j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase117.u0_4, SafePhase] <;> omega

private theorem pay117_5 (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase117.u0_5 j) := by
  apply paySource rem <;> simp only [CollatzResidualBase0Rank0Phase117.u0_5, SafePhase] <;> omega

theorem transfer117Even (rem : Remaining0) (j : Nat) :
    Transfer (CollatzResidualBase0Rank0Phase117.a0 j) := by
  intro hx
  have h1 := pay117_1 rem j ((meeting
    (CollatzResidualBase0Rank0Phase117.r0_0L j)
    (CollatzResidualBase0Rank0Phase117.r0_0R j)).mp hx)
  have h2 := pay117_2 rem j ((meeting
    (CollatzResidualBase0Rank0Phase117.r0_1L j)
    (CollatzResidualBase0Rank0Phase117.r0_1R j)).mp h1)
  have h3 := pay117_3 rem j ((meeting
    (CollatzResidualBase0Rank0Phase117.r0_2L j)
    (CollatzResidualBase0Rank0Phase117.r0_2R j)).mp h2)
  have h4 := pay117_4 rem j ((meeting
    (CollatzResidualBase0Rank0Phase117.r0_3L j)
    (CollatzResidualBase0Rank0Phase117.r0_3R j)).mp h3)
  have h5 := pay117_5 rem j ((meeting
    (CollatzResidualBase0Rank0Phase117.r0_4L j)
    (CollatzResidualBase0Rank0Phase117.r0_4R j)).mp h4)
  exact (meeting (CollatzResidualBase0Rank0Phase117.r0_5L j)
    (CollatzResidualBase0Rank0Phase117.r0_5R j)).mp h5

private theorem middleOutside54 (q : Nat) (notExceptional : q%27≠25) :
    b q%54≠9 := by
  unfold b
  omega

theorem transferMiddle (rem : Remaining0) (q : Nat)
    (ternary : a q%3≠2) : Transfer (b q) := by
  by_cases exceptional : q%27=25
  · have qEq : q=25+27*(q/27) := by omega
    let j := q/27
    have phases : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
    rcases phases with h | h | h
    · have eq : b q=CollatzResidualBase0Rank0Phase63.a (159+512*(j/3)) := by
        unfold b CollatzResidualBase0Rank0Phase63.a j
        omega
      rw [eq]
      exact transfer63 rem _
    · have eq : b q=Base0Lift1Direct.a1 (330+512*(j/3)) := by
        unfold b Base0Lift1Direct.a1 j
        omega
      rw [eq]
      exact transferLift1 rem _
    · have eq : b q=CollatzResidualBase0Rank0Phase117.a0 (250+256*(j/3)) := by
        unfold b CollatzResidualBase0Rank0Phase117.a0 j
        omega
      rw [eq]
      exact transfer117Even rem _
  · apply paySource rem
    · unfold b; omega
    · unfold a b at *; omega
    · exact middleOutside54 q exceptional
    · unfold b SafePhase; omega

theorem transferFamily (rem : Remaining0) (q : Nat)
    (ternary : a q%3≠2) : Transfer (a q) :=
  transferViaB q (transferMiddle rem q ternary)

theorem price (q : Nat) : 0 < b q ∧ b q < a q := by
  unfold a b
  omega

theorem restore (rem : Remaining0) :
    CollatzResidualBase0Rank0A11Favorable.Remaining0 := by
  intro i odd eligible no15 direct no45 no103 noOld noQ0 noQ3 noQ6
    noD17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 noReserve
    no58 noQ12 noPrior noH4 noH3 no59 no1 no63 no117 noFavor
  have admitted : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i :=
    ⟨odd,eligible,no15,direct,no45,no103,noOld,noQ0,noQ3,noQ6,
      noD17,noL15,noOdds,no24,noAdaptive,no12,noExit,noQ9,noReserve,
      no58,noQ12,noPrior,noH4,noH3,no59,no1,no63,no117⟩
  by_cases sector : i%2048=443
  · have eq : i=a (i/2048) := by unfold a; omega
    have ternary : a (i/2048)%3≠2 := by
      rw [←eq]
      rintro bad
      rcases eligible with ⟨noThree,_,_⟩
      apply noThree
      have : 3 ∣ i+1 := by
        apply Nat.dvd_iff_mod_eq_zero.mpr
        omega
      exact this
    rw [eq]
    exact transferFamily rem _ ternary
  · exact rem i admitted noFavor sector

private theorem noPrefix4539 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (eq : i=4539) : False := by
  cases pre <;> omega

private theorem terminal4539 {i s : Nat} (row : A11Favorable.Bank i s)
    (eq : i=4539) : s=1616 := by
  cases row <;> unfold A11Favorable.a at eq <;> omega

theorem notFavor4539 : ¬CollatzResidualBase0Rank0A11Favorable.Removed 4539 := by
  rintro ⟨_,_,s,h,u,row,entry,odd,phase⟩
  have terminal := terminal4539 row rfl
  have entry' : 1617=2^h*u := by omega
  cases h with
  | zero =>
      simp at entry' phase
      omega
  | succ h =>
      rw [Nat.pow_succ] at entry'
      have even : 2 ∣ 1617 := by
        refine ⟨2^h*u,?_⟩
        calc
          1617 = (2^h*2)*u := entry'
          _ = 2*(2^h*u) := by ac_rfl
      omega

theorem fresh4539 :
    CollatzResidualBase0Rank0A11Favorable.PriorAdmitted 4539 ∧
    ¬CollatzResidualBase0Rank0A11Favorable.Removed 4539 ∧
    4539%2048=443 := by
  have eligible : Eligible0 4539 := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨k,eq⟩; omega
    · rintro ⟨k,eq⟩; omega
    · rintro (⟨b,k,d,eq,_,_⟩ | ⟨b,k,d,eq,_,_⟩) <;> omega
  have no17 : 4539%32≠17 := by decide
  have no54 : 4539%54≠9 := by decide
  refine ⟨?_,notFavor4539,by decide⟩
  refine ⟨by decide,eligible,by decide,?_,noCylinder45 (by decide),by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨_,_,_,_,pre,_,_,_⟩; exact noPrefix4539 pre rfl
  · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
  · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
  · exact fun hit => no17 (Base0K1L15.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩; exact no17 (by rw [eq]; exact qOriginPhase q)
  · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
  · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
  · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
  · intro p eq; exact no54 (eq.symm ▸ origin59_mod54 p)
  · intro n eq; exact no54 (eq.symm ▸ origin1_mod54 n)
  · rintro ⟨n,eq⟩; exact no54 (eq.symm ▸ origin63_mod54 n)
  · rintro ⟨n,eq⟩; exact no54 (eq.symm ▸ origin117_mod54 n)

end Base0A11443
