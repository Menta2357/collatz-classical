import A797Order

namespace A797Row

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0A111431 (Outside)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Exterior : Prop := Outside A797Prelude.Phase797

private theorem later (rem : Exterior) : A7971387.Exterior :=
  A11OrderedRestoration.restrictOutside (fun _ h => Or.inr h) rem

private theorem payOuterCore (rem : Exterior) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (no54 : i%54≠9)
    (reserve : i%8192≠8191) (no15 : i%32≠15)
    (no45 : i%196608≠45) (no103 : i%128≠103)
    (no443 : i%2048≠443) (no205 : i%256≠205)
    (no343 : i%512≠343)
    (no17Or58 : i%32≠17 ∨ ¬Base0Corte58Q12.Removed58 i)
    (noR38 : ¬A1563R38.Hit i) (no797 : i%2048≠797) : Transfer i := by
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
  exact rem i (A7971387.priorNo54 i odd eligible no15 direct no45 no103 no54 no58)
    favorable no443 no205 no343 noR38 no797

theorem payOddCore (rem : Exterior) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (reserve : i%8192≠8191)
    (no15 : i%32≠15) (no45 : i%196608≠45)
    (no343 : i%512≠343) (noR38 : ¬A1563R38.Hit i)
    (no797 : i%2048≠797) : Transfer i := by
  by_cases nine : i%54=9
  · have eq : i=9+54*(i/54) := by omega
    rw [eq]
    exact A7971387.transfer9 (later rem) _
  by_cases old103 : i%128=103
  · have eq : i=CollatzResidualBase0Rank0Phase103.a (i/128) := by
      unfold CollatzResidualBase0Rank0Phase103.a; omega
    rw [eq]
    exact A7971387.pay103 (later rem) _ (eq ▸ ternary) (eq ▸ reserve)
  by_cases old443 : i%2048=443
  · have eq : i=Base0A11443.a (i/2048) := by unfold Base0A11443.a; omega
    rw [eq]
    exact A7971387.pay443 (later rem) _ (eq ▸ ternary)
  by_cases old205 : i%256=205
  · have eq : i=Base0A11Cut205.a (i/256) := by unfold Base0A11Cut205.a; omega
    rw [eq]
    exact A7971387.pay205 (later rem) _
  by_cases old58 : Base0Corte58Q12.Removed58 i
  · rcases old58 with ⟨s,_,eq⟩
    rw [eq]
    exact A7971387.pay58 (later rem) s
  exact payOuterCore rem i odd ternary nine reserve no15 no45 old103
    old443 old205 no343 (Or.inr old58) noR38 no797

theorem payOdd (rem : Exterior) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (reserve : i%8192≠8191)
    (no15 : i%32≠15) (no45 : i%196608≠45)
    (no343 : i%512≠343) (no1563 : i%2048≠1563)
    (no797 : i%2048≠797) : Transfer i :=
  payOddCore rem i odd ternary reserve no15 no45 no343
    (fun hit => no1563 (A1563R38.support hit)) no797

private theorem pathConv {x y k o B : Nat} {s : String}
    (p : Path x k y o B s) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {s t : String}
    (left : Path x k m o B s) (right : Path y l m p C t) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem payRow25Phase9 (rem : Exterior) (j : Nat) (phase9 : j%64=9) :
    Transfer (48+96*j) := by
  have p0 : Transfer (97+192*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (781+1536*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (100056+196608*j) := by
    rw [show 100056+196608*j=24+96*(1042+2048*j) by omega]
    exact A7971387.payRow1 (later rem) _
  have p3 : Transfer (72941541+143327232*j) := by
    apply payOdd rem <;> omega
  have p4 : Transfer (12982027+25509168*j) := by
    have jphase : j%128=9 ∨ j%128=73 := by omega
    have phases : (12982027+25509168*j)%2048=443 ∨
        (12982027+25509168*j)%2048=1467 := by
      rcases jphase with h | h <;> omega
    rcases phases with h443 | h1467
    · rw [show 12982027+25509168*j =
          Base0A11443.a ((12982027+25509168*j)/2048) by
            unfold Base0A11443.a; omega]
      exact A7971387.pay443 (later rem) _
        (by unfold Base0A11443.a; omega)
    · have hpay : ∀ i : Nat, i%2048=1467 → i%3≠2 → Transfer i := by
        intro i hp ht
        apply payOdd rem i <;> omega
      exact hpay _ h1467 (by omega)
  have p5 : Transfer (553899849+1088391168*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (839338847092+1649267441664*j) := by
    rw [show 839338847092+1649267441664*j=52+96*(8743112990+17179869184*j) by omega]
    exact A7971387.payRow3 (later rem) _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r48_96L0 j)
    (Base0Rank1Complete.r48_96R0 j)).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r48_96L1 j)
    (Base0Rank1Complete.r48_96R1 j)).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r48_96L2 j)
    (Base0Rank1Complete.r48_96R2 j)).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r48_96L3 j)
    (Base0Rank1Complete.r48_96R3 j)).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r48_96L4 j)
    (Base0Rank1Complete.r48_96R4 j)).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r48_96L5 j)
    (Base0Rank1Complete.r48_96R5 j)).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r48_96L6 j)
    (Base0Rank1Complete.r48_96R6 j)).mp h5)
  exact (meeting (Base0Rank1Complete.r48_96L7 j)
    (Base0Rank1Complete.r48_96R7 j)).mp h6

theorem payRow24 (rem : Exterior) (j : Nat) :
    Transfer (28+96*j) := by
  have p0 : Transfer (57+192*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (1384+4608*j) := by
    rw [show 1384+4608*j=40+96*(14+48*j) by omega]
    exact A7971387.payRow2 (later rem) _
  have p2 : Transfer (1845+6144*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (177192+589824*j) := by
    rw [show 177192+589824*j=72+96*(1845+6144*j) by omega]
    exact A7971387.payRow7 (later rem) _
  have p4 : Transfer (199339+663552*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (797355+2654208*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (945012+3145728*j) := by
    rw [show 945012+3145728*j=84+96*(9843+32768*j) by omega]
    exact A7971387.payRow5 (later rem) _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r28_96L0 j)
    (Base0Rank1Complete.r28_96R0 j)).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r28_96L1 j)
    (Base0Rank1Complete.r28_96R1 j)).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r28_96L2 j)
    (Base0Rank1Complete.r28_96R2 j)).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r28_96L3 j)
    (Base0Rank1Complete.r28_96R3 j)).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r28_96L4 j)
    (Base0Rank1Complete.r28_96R4 j)).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r28_96L5 j)
    (Base0Rank1Complete.r28_96R5 j)).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r28_96L6 j)
    (Base0Rank1Complete.r28_96R6 j)).mp h5)
  exact (meeting (Base0Rank1Complete.r28_96L7 j)
    (Base0Rank1Complete.r28_96R7 j)).mp h6

theorem payRow26 (rem : Exterior) (j : Nat) :
    Transfer (60+96*j) := by
  have p0 : Transfer (121+192*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (2920+4608*j) := by
    rw [show 2920+4608*j=40+96*(30+48*j) by omega]
    exact A7971387.payRow2 (later rem) _
  have p2 : Transfer (124600+196608*j) := by
    rw [show 124600+196608*j=88+96*(1297+2048*j) by omega]
    exact A7971387.payRow6 (later rem) _
  have p3 : Transfer (118272+186624*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨1232+1944*j, by omega⟩
  have p4 : Transfer (420523+663552*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (1682091+2654208*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (1993588+3145728*j) := by
    rw [show 1993588+3145728*j=52+96*(20766+32768*j) by omega]
    exact A7971387.payRow3 (later rem) _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r60_96L0 j)
    (Base0Rank1Complete.r60_96R0 j)).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r60_96L1 j)
    (Base0Rank1Complete.r60_96R1 j)).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r60_96L2 j)
    (Base0Rank1Complete.r60_96R2 j)).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r60_96L3 j)
    (Base0Rank1Complete.r60_96R3 j)).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r60_96L4 j)
    (Base0Rank1Complete.r60_96R4 j)).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r60_96L5 j)
    (Base0Rank1Complete.r60_96R5 j)).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r60_96L6 j)
    (Base0Rank1Complete.r60_96R6 j)).mp h5)
  exact (meeting (Base0Rank1Complete.r60_96L7 j)
    (Base0Rank1Complete.r60_96R7 j)).mp h6

theorem payRow29 (rem : Exterior) (j : Nat) :
    Transfer (4+288*j) := by
  have p0 : Transfer (12+768*j) := by
    rw [show 12+768*j=12+96*(0+8*j) by omega]
    exact A7971387.payRow0 (later rem) _
  have p1 : Transfer (3256+196608*j) := by
    rw [show 3256+196608*j=88+96*(33+2048*j) by omega]
    exact A7971387.payRow6 (later rem) _
  have p2 : Transfer (4884+294912*j) := by
    rw [show 4884+294912*j=84+96*(50+3072*j) by omega]
    exact A7971387.payRow5 (later rem) _
  have p3 : Transfer (9768+589824*j) := by
    rw [show 9768+589824*j=72+96*(101+6144*j) by omega]
    exact A7971387.payRow7 (later rem) _
  have p4 : Transfer (912+55296*j) := by
    rw [show 912+55296*j=48+96*(9+576*j) by omega]
    exact payRow25Phase9 rem _ (by omega)
  have p5 : Transfer (151+9216*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (6472+393216*j) := by
    rw [show 6472+393216*j=40+96*(67+4096*j) by omega]
    exact A7971387.payRow2 (later rem) _
  have p7 : Transfer (10368+629856*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨108+6561*j, by omega⟩
  have p8 : Transfer (20736+1259712*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨216+13122*j, by omega⟩
  have p9 : Transfer (174763+10616832*j) := by
    apply payOdd rem <;> omega
  have p10 : Transfer (93312+5668704*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨972+59049*j, by omega⟩
  have p11 : Transfer (1572867+95551488*j) := by
    apply payOdd rem <;> omega
  have p12 : Transfer (4718595+286654464*j) := by
    apply payOdd rem <;> omega
  have p13 : Transfer (14155779+859963392*j) := by
    apply payOdd rem <;> omega
  have p14 : Transfer (42467331+2579890176*j) := by
    apply payOdd rem <;> omega
  have p15 : Transfer (15116544+918330048*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨157464+9565938*j, by omega⟩
  have p16 : Transfer (424194300+25769803776*j) := by
    rw [show 424194300+25769803776*j=60+96*(4418690+268435456*j) by omega]
    exact payRow26 rem _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r4_288L0 j)
    (Base0Rank1Complete.r4_288R0 j)).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r4_288L1 j)
    (Base0Rank1Complete.r4_288R1 j)).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r4_288L2 j)
    (Base0Rank1Complete.r4_288R2 j)).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r4_288L3 j)
    (Base0Rank1Complete.r4_288R3 j)).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r4_288L4 j)
    (Base0Rank1Complete.r4_288R4 j)).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r4_288L5 j)
    (Base0Rank1Complete.r4_288R5 j)).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r4_288L6 j)
    (Base0Rank1Complete.r4_288R6 j)).mp h5)
  have h7 := p7 ((meeting (Base0Rank1Complete.r4_288L7 j)
    (Base0Rank1Complete.r4_288R7 j)).mp h6)
  have h8 := p8 ((meeting (Base0Rank1Complete.r4_288L8 j)
    (Base0Rank1Complete.r4_288R8 j)).mp h7)
  have h9 := p9 ((meeting (Base0Rank1Complete.r4_288L9 j)
    (Base0Rank1Complete.r4_288R9 j)).mp h8)
  have h10 := p10 ((meeting (Base0Rank1Complete.r4_288L10 j)
    (Base0Rank1Complete.r4_288R10 j)).mp h9)
  have h11 := p11 ((meeting (Base0Rank1Complete.r4_288L11 j)
    (Base0Rank1Complete.r4_288R11 j)).mp h10)
  have h12 := p12 ((meeting (Base0Rank1Complete.r4_288L12 j)
    (Base0Rank1Complete.r4_288R12 j)).mp h11)
  have h13 := p13 ((meeting (Base0Rank1Complete.r4_288L13 j)
    (Base0Rank1Complete.r4_288R13 j)).mp h12)
  have h14 := p14 ((meeting (Base0Rank1Complete.r4_288L14 j)
    (Base0Rank1Complete.r4_288R14 j)).mp h13)
  have h15 := p15 ((meeting (Base0Rank1Complete.r4_288L15 j)
    (Base0Rank1Complete.r4_288R15 j)).mp h14)
  have h16 := p16 ((meeting (Base0Rank1Complete.r4_288L16 j)
    (Base0Rank1Complete.r4_288R16 j)).mp h15)
  exact (meeting (Base0Rank1Complete.r4_288L17 j)
    (Base0Rank1Complete.r4_288R17 j)).mp h16

theorem payRow31 (rem : Exterior) (j : Nat) :
    Transfer (36+288*j) := by
  have p0 : Transfer (73+576*j) := by
    apply payOdd rem <;> omega
  have p1 : Transfer (589+4608*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (4717+36864*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (50296+393216*j) := by
    rw [show 50296+393216*j=88+96*(523+4096*j) by omega]
    exact A7971387.payRow6 (later rem) _
  have p4 : Transfer (429684+3359232*j) := by
    rw [show 429684+3359232*j=84+96*(4475+34992*j) by omega]
    exact A7971387.payRow5 (later rem) _
  have p5 : Transfer (95484+746496*j) := by
    rw [show 95484+746496*j=60+96*(994+7776*j) by omega]
    exact payRow26 rem _
  have p6 : Transfer (1767+13824*j) := by
    apply payOdd rem <;> omega
  have p7 : Transfer (12555+98304*j) := by
    apply payOdd rem <;> omega
  have p8 : Transfer (4704+36864*j) := by
    rw [show 4704+36864*j=96+192*(24+192*j) by omega]
    exact A7971387.payRow18 (later rem) _
  have p9 : Transfer (7056+55296*j) := by
    rw [show 7056+55296*j=48+96*(73+576*j) by omega]
    exact payRow25Phase9 rem _ (by omega)
  have p10 : Transfer (2976+23328*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨31+243*j, by omega⟩
  have p11 : Transfer (5952+46656*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨62+486*j, by omega⟩
  have p12 : Transfer (12540+98304*j) := by
    rw [show 12540+98304*j=60+96*(130+1024*j) by omega]
    exact payRow26 rem _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r36_288L0 j)
    (Base0Rank1Complete.r36_288R0 j)).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r36_288L1 j)
    (Base0Rank1Complete.r36_288R1 j)).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r36_288L2 j)
    (Base0Rank1Complete.r36_288R2 j)).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r36_288L3 j)
    (Base0Rank1Complete.r36_288R3 j)).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r36_288L4 j)
    (Base0Rank1Complete.r36_288R4 j)).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r36_288L5 j)
    (Base0Rank1Complete.r36_288R5 j)).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r36_288L6 j)
    (Base0Rank1Complete.r36_288R6 j)).mp h5)
  have h7 := p7 ((meeting (Base0Rank1Complete.r36_288L7 j)
    (Base0Rank1Complete.r36_288R7 j)).mp h6)
  have h8 := p8 ((meeting (Base0Rank1Complete.r36_288L8 j)
    (Base0Rank1Complete.r36_288R8 j)).mp h7)
  have h9 := p9 ((meeting (Base0Rank1Complete.r36_288L9 j)
    (Base0Rank1Complete.r36_288R9 j)).mp h8)
  have h10 := p10 ((meeting (Base0Rank1Complete.r36_288L10 j)
    (Base0Rank1Complete.r36_288R10 j)).mp h9)
  have h11 := p11 ((meeting (Base0Rank1Complete.r36_288L11 j)
    (Base0Rank1Complete.r36_288R11 j)).mp h10)
  have h12 := p12 ((meeting (Base0Rank1Complete.r36_288L12 j)
    (Base0Rank1Complete.r36_288R12 j)).mp h11)
  exact (meeting (Base0Rank1Complete.r36_288L13 j)
    (Base0Rank1Complete.r36_288R13 j)).mp h12

theorem payRow32 (rem : Exterior) (j : Nat) :
    Transfer (228+288*j) := by
  have p0 : Transfer (2440+3072*j) := by
    rw [show 2440+3072*j=40+96*(25+32*j) by omega]
    exact A7971387.payRow2 (later rem) _
  have p1 : Transfer (10983+13824*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (78091+98304*j) := by
    apply payOdd rem <;> omega
  have p3 : Transfer (312328+393216*j) := by
    rw [show 312328+393216*j=40+96*(3253+4096*j) by omega]
    exact A7971387.payRow2 (later rem) _
  have p4 : Transfer (936981+1179648*j) := by
    apply payOdd rem <;> omega
  have p5 : Transfer (18528+23328*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨193+243*j, by omega⟩
  have p6 : Transfer (37056+46656*j) := by
    exact A7971387.payDiv96 (later rem) _ ⟨386+486*j, by omega⟩
  have p7 : Transfer (78076+98304*j) := by
    rw [show 78076+98304*j=28+96*(813+1024*j) by omega]
    exact payRow24 rem _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r228_288L0 j)
    (Base0Rank1Complete.r228_288R0 j)).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r228_288L1 j)
    (Base0Rank1Complete.r228_288R1 j)).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r228_288L2 j)
    (Base0Rank1Complete.r228_288R2 j)).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r228_288L3 j)
    (Base0Rank1Complete.r228_288R3 j)).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r228_288L4 j)
    (Base0Rank1Complete.r228_288R4 j)).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r228_288L5 j)
    (Base0Rank1Complete.r228_288R5 j)).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r228_288L6 j)
    (Base0Rank1Complete.r228_288R6 j)).mp h5)
  have h7 := p7 ((meeting (Base0Rank1Complete.r228_288L7 j)
    (Base0Rank1Complete.r228_288R7 j)).mp h6)
  exact (meeting (Base0Rank1Complete.r228_288L8 j)
    (Base0Rank1Complete.r228_288R8 j)).mp h7

theorem payRow43 (rem : Exterior) (j : Nat) :
    Transfer (448+1152*j) := by
  have p0 : Transfer (2392+6144*j) := by
    rw [show 2392+6144*j=88+96*(24+64*j) by omega]
    exact A7971387.payRow6 (later rem) _
  have p1 : Transfer (172299+442368*j) := by
    apply payOdd rem <;> omega
  have p2 : Transfer (86148+221184*j) := by
    rw [show 86148+221184*j=36+288*(299+768*j) by omega]
    exact payRow31 rem _
  have p3 : Transfer (516952+1327104*j) := by
    rw [show 516952+1327104*j=88+96*(5384+13824*j) by omega]
    exact A7971387.payRow6 (later rem) _
  have p4 : Transfer (4135596+10616832*j) := by
    rw [show 4135596+10616832*j=12+96*(43079+110592*j) by omega]
    exact A7971387.payRow0 (later rem) _
  have p5 : Transfer (6978819+17915904*j) := by
    apply payOdd rem <;> omega
  have p6 : Transfer (184011+472392*j) := by
    have noHit : ¬A1563R38.Hit (184011+472392*j) := by
      rintro ⟨t,eq,_⟩
      have hm : (184011+472392*j)%24=3 := by omega
      have hn : A1563History.seed t%24=19 := by
        unfold A1563History.seed; omega
      rw [eq] at hm
      omega
    apply payOddCore rem <;> omega
  have p7 : Transfer (334983172+859963392*j) := by
    rw [show 334983172+859963392*j=4+288*(1163136+2985984*j) by omega]
    exact payRow29 rem _
  have p8 : Transfer (117634692+301989888*j) := by
    rw [show 117634692+301989888*j=228+288*(408453+1048576*j) by omega]
    exact payRow32 rem _
  intro hx
  have h0 := p0 ((meeting (Base0Rank1Complete.r448_1152L0 j)
    (Base0Rank1Complete.r448_1152R0 j)).mp hx)
  have h1 := p1 ((meeting (Base0Rank1Complete.r448_1152L1 j)
    (Base0Rank1Complete.r448_1152R1 j)).mp h0)
  have h2 := p2 ((meeting (Base0Rank1Complete.r448_1152L2 j)
    (Base0Rank1Complete.r448_1152R2 j)).mp h1)
  have h3 := p3 ((meeting (Base0Rank1Complete.r448_1152L3 j)
    (Base0Rank1Complete.r448_1152R3 j)).mp h2)
  have h4 := p4 ((meeting (Base0Rank1Complete.r448_1152L4 j)
    (Base0Rank1Complete.r448_1152R4 j)).mp h3)
  have h5 := p5 ((meeting (Base0Rank1Complete.r448_1152L5 j)
    (Base0Rank1Complete.r448_1152R5 j)).mp h4)
  have h6 := p6 ((meeting (Base0Rank1Complete.r448_1152L6 j)
    (Base0Rank1Complete.r448_1152R6 j)).mp h5)
  have h7 := p7 ((meeting (Base0Rank1Complete.r448_1152L7 j)
    (Base0Rank1Complete.r448_1152R7 j)).mp h6)
  have h8 := p8 ((meeting (Base0Rank1Complete.r448_1152L8 j)
    (Base0Rank1Complete.r448_1152R8 j)).mp h7)
  exact (meeting (Base0Rank1Complete.r448_1152L9 j)
    (Base0Rank1Complete.r448_1152R9 j)).mp h8

end A797Row
