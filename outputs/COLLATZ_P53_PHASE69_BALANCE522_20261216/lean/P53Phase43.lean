import P53Rank43

namespace P53Local43
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Local345 (Meet move)
open P53Local376 (joinPaths)
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def Live (i : Nat) := P53Local376.Live i ∧ ¬P53Local376.Target i
def Exterior : Prop := ∀ j, Live j → ¬Target j → Transfer j
def IH (a : Nat) : Prop :=
  ∀ j, Live j → ¬Target j → 4096 * rank j < 729 * rank a → Transfer j

theorem liveSpec (i : Nat) : Live i ↔
    P53Weighted.Need i ∧ ¬(CollatzResidualBase0Rank0P53Phase217_1557.Prior i ∨
       P53Local376.Target i) := by
  constructor
  · rintro ⟨hl,off⟩
    obtain ⟨need,old⟩ := (P53Local376.liveSpec i).mp hl
    exact ⟨need,fun p => p.elim old off⟩
  · rintro ⟨need,no⟩
    exact ⟨(P53Local376.liveSpec i).mpr ⟨need,fun p => no (Or.inl p)⟩,fun p => no (Or.inr p)⟩

def Use (a j : Nat) : Prop :=
  AutoRank.Edge extra j a ∧ ¬P53Local29.Target j ∧ (P53Repair677.Allowed j ∨ Transfer j)

theorem pay {a j : Nat} (ih : IH a) (ok : Use a j) : Transfer j := by
  obtain ⟨edge,no29,⟨allowed,n39,n677⟩|done⟩ := ok
  · obtain ⟨need,cut,_⟩ := P53Local345.admissible allowed
    have old : ¬Prior j := fun h => h.elim cut (fun q => q.elim allowed.2.1 allowed.2.2)
    have live : P53Local376.Live j :=
      ⟨⟨need,fun h => h.elim old (fun q => q.elim n39 n677)⟩,no29⟩
    have hn := noReentry edge
    exact ih j ⟨live,hn.2⟩ hn.1 (contraction (includes edge))
  · exact done

/-- Each constructor keeps a and the clock limit fixed. Only the current
    left endpoint changes. The final right endpoint is the original Y. -/
inductive Route (a lim : Nat) : Nat → Nat → Prop where
  | finish {x} (last : Meet lim x (Y a)) : Route a lim x 0
  | step {x j n} (cross : Meet lim x (X j)) (ok : Use a j)
      (rest : Route a lim (Y j) n) : Route a lim x (n+1)

theorem runRoute {a lim x n : Nat} (ih : IH a) (route : Route a lim x n) :
    Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur => exact fun hx => recur (pay ih ok ((move cross).mp hx))


theorem source (a p t b d : Nat) (ok : P53N17.Allowed b d)
    (n1075 : b%Nat.gcd d 2048 ≠ 1075%Nat.gcd d 2048)
    (n199 : b%Nat.gcd d 256 ≠ 199%Nat.gcd d 256)
    (n7 : b%Nat.gcd d 2048 ≠ 7%Nat.gcd d 2048)
    (n941 : b%Nat.gcd d 2048 ≠ 941%Nat.gcd d 2048)
    (n283 : b%Nat.gcd d 2048 ≠ 283%Nat.gcd d 2048)
    (n13 : b%Nat.gcd d 2048 ≠ 13%Nat.gcd d 2048)
    (n21 : b%Nat.gcd d 2048 ≠ 21%Nat.gcd d 2048)
    (n25 : b%Nat.gcd d 2048 ≠ 25%Nat.gcd d 2048)
    (n1 : b%Nat.gcd d 2048 ≠ 1%Nat.gcd d 2048)
    (n27 : b%Nat.gcd d 2048 ≠ 27%Nat.gcd d 2048)
    (n31 : b%Nat.gcd d 2048 ≠ 31%Nat.gcd d 2048)
    (n33 : b%Nat.gcd d 2048 ≠ 33%Nat.gcd d 2048)
    (n37 : b%Nat.gcd d 2048 ≠ 37%Nat.gcd d 2048)
    (n39 : b%Nat.gcd d 2048 ≠ 39%Nat.gcd d 2048)
    (n677 : b%Nat.gcd d 2048 ≠ 677%Nat.gcd d 2048)
    (n29 : b%Nat.gcd d 2048 ≠ 29%Nat.gcd d 2048)
    (mem : (⟨a,p,b,d⟩ : Four.Row) ∈ extra) :
    Use (a+p*t) (b+d*t) := by
  refine ⟨⟨⟨a,p,b,d⟩,mem,t,rfl,rfl⟩,P53Three.affineAvoid n29,?_⟩
  rcases ok with ⟨safe,n3,n341⟩
  let j := b+d*t
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact Or.inr (P53Flex.neighborTransfer ng)
  by_cases direct : Base0Direct27.Direct j
  · exact Or.inr (Base0Direct27.transfer _ direct)
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact Or.inr (CollatzResidualBase0Rank0A11Favorable.transferRemoved fav)
  have hu := P53Flex.uOfFlex (P53Flex.affineFlex b d t safe) ng direct fav
  have off : PhaseSeven.Off j :=
    ⟨P53Three.affineAvoid n3,P53Three.affineAvoid n341,P53Three.affineAvoid n1075,
     P53Three.affineAvoid n199,P53Three.affineAvoid n7⟩
  have old : P53Phase25.Allowed j :=
    ⟨⟨⟨hu,off,P53Three.affineAvoid n941,P53Three.affineAvoid n283⟩,
      P53Three.affineAvoid n13⟩,P53Three.affineAvoid n21,P53Three.affineAvoid n25⟩
  have un : ¬P53Local322.Target j :=
    fun h => h.elim (P53Three.affineAvoid n1)
      (fun r => r.elim (P53Three.affineAvoid n27) (P53Three.affineAvoid n31))
  exact Or.inl ⟨⟨⟨old,un⟩,P53Three.affineAvoid n33,P53Three.affineAvoid n37⟩,
    P53Three.affineAvoid n39,P53Three.affineAvoid n677⟩


theorem path43_0 (t : Nat) :
    Path (X (43+6144*t)) 4 (74+10368*t) 2 5 "OOEE" := by
  have base : Path 131 4 74 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (43+6144*t)=131+18432*t by unfold X; omega]
  exact liftAffine (z:=1152) base (by decide) (by decide) t

theorem path43_1 (t : Nat) :
    Path (X (1393+196608*t)) 9 (74+10368*t) 2 259 "OEEEEEEEO" := by
  have base : Path 4181 9 74 2 259 "OEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (1393+196608*t)=4181+589824*t by unfold X; omega]
  exact liftAffine (z:=1152) base (by decide) (by decide) t

theorem path43_2 (t : Nat) :
    Path (Y (1393+196608*t)) 0 (37631+5308416*t) 0 0 "" := by
  have base : Path 37631 0 37631 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (1393+196608*t)=37631+5308416*t by unfold Y; omega]
  exact liftAffine (z:=5308416) base (by decide) (by decide) t

theorem path43_3 (t : Nat) :
    Path (X (12543+1769472*t)) 0 (37631+5308416*t) 0 0 "" := by
  have base : Path 37631 0 37631 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (12543+1769472*t)=37631+5308416*t by unfold X; omega]
  exact liftAffine (z:=5308416) base (by decide) (by decide) t

theorem path43_4 (t : Nat) :
    Path (Y (12543+1769472*t)) 14 (45209+6377292*t) 7 8909 "OEOOEOOEEEOOEE" := by
  have base : Path 338681 14 45209 7 8909 "OEOOEOOEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (12543+1769472*t)=338681+47775744*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem path43_5 (t : Nat) :
    Path (X (150523+21233664*t)) 16 (45209+6377292*t) 8 59693 "OOEEOEOOEOEOEEEO" := by
  have base : Path 451571 16 45209 8 59693 "OOEEOEOOEOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (150523+21233664*t)=451571+63700992*t by unfold X; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path43_6 (t : Nat) :
    Path (Y (150523+21233664*t)) 12 (8930+1259712*t) 2 11 "OEEOEEEEEEEE" := by
  have base : Path 4064141 12 8930 2 11 "OEEOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (150523+21233664*t)=4064141+573308928*t by unfold Y; omega]
  exact liftAffine (z:=139968) base (by decide) (by decide) t

theorem path43_7 (t : Nat) :
    Path (X (44587+6291456*t)) 15 (8930+1259712*t) 7 78559 "OOEEEOEEEEOOOEO" := by
  have base : Path 133763 15 8930 7 78559 "OOEEEOEEEEOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (44587+6291456*t)=133763+18874368*t by unfold X; omega]
  exact liftAffine (z:=576) base (by decide) (by decide) t

theorem path43_8 (t : Nat) :
    Path (Y (44587+6291456*t)) 3 (451451+63700992*t) 1 1 "OEE" := by
  have base : Path 1203869 3 451451 1 1 "OEE" := by
    unfold Path; decide +kernel
  rw [show Y (44587+6291456*t)=1203869+169869312*t by unfold Y; omega]
  exact liftAffine (z:=21233664) base (by decide) (by decide) t

theorem path43_9 (t : Nat) :
    Path (X (150483+21233664*t)) 0 (451451+63700992*t) 0 0 "" := by
  have base : Path 451451 0 451451 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (150483+21233664*t)=451451+63700992*t by unfold X; omega]
  exact liftAffine (z:=63700992) base (by decide) (by decide) t

theorem path43_10 (t : Nat) :
    Path (Y (150483+21233664*t)) 9 (23807+3359232*t) 1 1 "OEEEEEEEE" := by
  have base : Path 4063061 9 23807 1 1 "OEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (150483+21233664*t)=4063061+573308928*t by unfold Y; omega]
  exact liftAffine (z:=1119744) base (by decide) (by decide) t

theorem path43_11 (t : Nat) :
    Path (X (4179+589824*t)) 7 (23807+3359232*t) 5 319 "OOEOOEO" := by
  have base : Path 12539 7 23807 5 319 "OOEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (4179+589824*t)=12539+1769472*t by unfold X; omega]
  exact liftAffine (z:=13824) base (by decide) (by decide) t

theorem path43_12 (t : Nat) :
    Path (Y (4179+589824*t)) 16 (47+6561*t) 3 33161 "OEEEEEEOEEEEEEEO" := by
  have base : Path 112853 16 47 3 33161 "OEEEEEEOEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (4179+589824*t)=112853+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path43_13 (t : Nat) :
    Path (X (789+110592*t)) 12 (47+6561*t) 4 623 "OEOEOEEEEOEE" := by
  have base : Path 2369 12 47 4 623 "OEOEOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (789+110592*t)=2369+331776*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path43_14 (t : Nat) :
    Path (Y (789+110592*t)) 11 (2531+354294*t) 5 1999 "OOEOEEEEOEO" := by
  have base : Path 21323 11 2531 5 1999 "OOEOEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (789+110592*t)=21323+2985984*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem path43_15 (t : Nat) :
    Path (X (4737+663552*t)) 12 (2531+354294*t) 6 5699 "OEEEOEOOOOEE" := by
  have base : Path 14213 12 2531 6 5699 "OEEEOEOOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (4737+663552*t)=14213+1990656*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem path43_16 (t : Nat) :
    Path (Y (4737+663552*t)) 12 (7589+1062882*t) 5 227 "OOOOEOEEEEEE" := by
  have base : Path 127919 12 7589 5 227 "OOOOEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4737+663552*t)=127919+17915904*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem path43_17 (t : Nat) :
    Path (X (101049+14155776*t)) 18 (7589+1062882*t) 8 450227 "OEEOEOEEOEEEOOEOEO" := by
  have base : Path 303149 18 7589 8 450227 "OEEOEOEEOEEEOOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (101049+14155776*t)=303149+42467328*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem path43_18 (t : Nat) :
    Path (Y (101049+14155776*t)) 17 (45524+6377292*t) 7 35587 "OOOEEEEEOOEOEEOEE" := by
  have base : Path 2728343 17 45524 7 35587 "OOOEEEEEOOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (101049+14155776*t)=2728343+382205952*t by unfold Y; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem path43_19 (t : Nat) :
    Path (X (170517+23887872*t)) 13 (45524+6377292*t) 6 10471 "OEOEOEEEOEOEO" := by
  have base : Path 511553 13 45524 6 10471 "OEOEOEEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (170517+23887872*t)=511553+71663616*t by unfold X; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem path43_20 (t : Nat) :
    Path (Y (170517+23887872*t)) 10 (121394+17006112*t) 3 23 "OOEOEEEEEE" := by
  have base : Path 4603979 10 121394 3 23 "OOEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (170517+23887872*t)=4603979+644972544*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path43_21 (t : Nat) :
    Path (X (134727+18874368*t)) 16 (121394+17006112*t) 9 143195 "OOOEEEOOEEOOEOEO" := by
  have base : Path 404183 16 121394 9 143195 "OOOEEEOOEEOOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (134727+18874368*t)=404183+56623104*t by unfold X; omega]
  exact liftAffine (z:=864) base (by decide) (by decide) t

theorem path43_22 (t : Nat) :
    Path (Y (134727+18874368*t)) 18 (1124+157464*t) 4 287 "OEOEEOEOEEEEEEEEEE" := by
  have base : Path 3637649 18 1124 4 287 "OEOEEOEOEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (134727+18874368*t)=3637649+509607936*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem path43_23 (t : Nat) :
    Path (Y (43+6144*t)) 8 (1124+157464*t) 5 761 "OEEOOEOO" := by
  have base : Path 1181 8 1124 5 761 "OEEOOEOO" := by
    unfold Path; decide +kernel
  rw [show Y (43+6144*t)=1181+165888*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem route43 (t : Nat) : Route (43+6144*t) 18 (X (43+6144*t)) 11 := by
  refine Route.step (joinPaths (path43_0 t) (path43_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 1393 196608
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=0) rfl)
  refine Route.step (joinPaths (path43_2 t) (path43_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 12543 1769472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=1) rfl)
  refine Route.step (joinPaths (path43_4 t) (path43_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 150523 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=2) rfl)
  refine Route.step (joinPaths (path43_6 t) (path43_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 44587 6291456
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=3) rfl)
  refine Route.step (joinPaths (path43_8 t) (path43_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 150483 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=4) rfl)
  refine Route.step (joinPaths (path43_10 t) (path43_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 4179 589824
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=5) rfl)
  refine Route.step (joinPaths (path43_12 t) (path43_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 789 110592
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=6) rfl)
  refine Route.step (joinPaths (path43_14 t) (path43_15 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 4737 663552
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=7) rfl)
  refine Route.step (joinPaths (path43_16 t) (path43_17 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 101049 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=8) rfl)
  refine Route.step (joinPaths (path43_18 t) (path43_19 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 170517 23887872
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=9) rfl)
  refine Route.step (joinPaths (path43_20 t) (path43_21 t) (by decide) (by decide)) ?_ ?_
  · exact source 43 6144 t 134727 18874368
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=10) rfl)
  exact Route.finish (joinPaths (path43_22 t) (path43_23 t) (by decide) (by decide))

theorem path2091_0 (t : Nat) :
    Path (X (2091+6144*t)) 2 (14120+41472*t) 2 5 "OO" := by
  have base : Path 6275 2 14120 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (2091+6144*t)=6275+18432*t by unfold X; omega]
  exact liftAffine (z:=4608) base (by decide) (by decide) t

theorem path2091_1 (t : Nat) :
    Path (X (535513+1572864*t)) 10 (14120+41472*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 1606541 10 14120 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (535513+1572864*t)=1606541+4718592*t by unfold X; omega]
  exact liftAffine (z:=4608) base (by decide) (by decide) t

theorem path2091_2 (t : Nat) :
    Path (Y (535513+1572864*t)) 18 (361880+1062882*t) 8 18089 "OOOEEOEOOEOOEEEEEE" := by
  have base : Path 14458871 18 361880 8 18089 "OOOEEOEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (535513+1572864*t)=14458871+42467328*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem path2091_3 (t : Nat) :
    Path (X (602451+1769472*t)) 15 (361880+1062882*t) 8 27685 "OOEOOEOOEOEEEEO" := by
  have base : Path 1807355 15 361880 8 27685 "OOEOOEOOEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (602451+1769472*t)=1807355+5308416*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem path2091_4 (t : Nat) :
    Path (Y (602451+1769472*t)) 12 (321671+944784*t) 4 2459 "OEEEEEEOOOEE" := by
  have base : Path 16266197 12 321671 4 2459 "OEEEEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (602451+1769472*t)=16266197+47775744*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem path2091_5 (t : Nat) :
    Path (X (66937+196608*t)) 12 (321671+944784*t) 8 30323 "OEEOEOOOOOEO" := by
  have base : Path 200813 12 321671 8 30323 "OEEOEOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (66937+196608*t)=200813+589824*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem path2091_6 (t : Nat) :
    Path (Y (66937+196608*t)) 8 (1715543+5038848*t) 5 491 "OOOEEEOO" := by
  have base : Path 1807319 8 1715543 5 491 "OOOEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (66937+196608*t)=1807319+5308416*t by unfold Y; omega]
  exact liftAffine (z:=20736) base (by decide) (by decide) t

theorem path2091_7 (t : Nat) :
    Path (X (4284019+12582912*t)) 14 (1715543+5038848*t) 7 3479 "OOEOOOEOEOEEEE" := by
  have base : Path 12852059 14 1715543 7 3479 "OOEOOOEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (4284019+12582912*t)=12852059+37748736*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path2091_8 (t : Nat) :
    Path (Y (4284019+12582912*t)) 16 (47654+139968*t) 3 2153 "OEEEEOEEEEEOEEEE" := by
  have base : Path 115668533 16 47654 3 2153 "OEEEEOEEEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4284019+12582912*t)=115668533+339738624*t by unfold Y; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem path2091_9 (t : Nat) :
    Path (Y (2091+6144*t)) 5 (47654+139968*t) 3 49 "OEEOO" := by
  have base : Path 56477 5 47654 3 49 "OEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (2091+6144*t)=56477+165888*t by unfold Y; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem route2091 (t : Nat) : Route (2091+6144*t) 18 (X (2091+6144*t)) 4 := by
  refine Route.step (joinPaths (path2091_0 t) (path2091_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 2091 6144 t 535513 1572864
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=11) rfl)
  refine Route.step (joinPaths (path2091_2 t) (path2091_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 2091 6144 t 602451 1769472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=12) rfl)
  refine Route.step (joinPaths (path2091_4 t) (path2091_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 2091 6144 t 66937 196608
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=13) rfl)
  refine Route.step (joinPaths (path2091_6 t) (path2091_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 2091 6144 t 4284019 12582912
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=14) rfl)
  exact Route.finish (joinPaths (path2091_8 t) (path2091_9 t) (by decide) (by decide))

theorem liveSplit {i : Nat} (p : Target i) (need : P53Weighted.Need i) :
    (∃ t, i=43+6144*t) ∨ (∃ t, i=2091+6144*t) := by
  have ht := P53Local322.needTernary need
  unfold Target at p
  by_cases z : i%6144=43
  · exact Or.inl ⟨i/6144,by omega⟩
  · exact Or.inr ⟨i/6144,by omega⟩

theorem thirdExcluded (t : Nat) : ¬P53Weighted.Need (4139+6144*t) := by
  intro need
  have ht := P53Local322.needTernary need
  omega

theorem phase43 (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : IH i) : Transfer i := by
  rcases liveSplit p need with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact runRoute ih (route43 t)
  · exact runRoute ih (route2091 t)

theorem strictCalls (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : ∀ j, Live j → ¬Target j → rank j < rank i → Transfer j) : Transfer i :=
  phase43 i p need (fun j live off down => ih j live off (by omega))

theorem fromExterior (ext : Exterior) (i : Nat) (p : Target i)
    (need : P53Weighted.Need i) : Transfer i :=
  phase43 i p need (fun j live off _ => ext j live off)

theorem pendingWitness : Live 43 ∧ Target 43 :=
  ⟨CollatzResidualBase0Rank0P53Phase217_1557.pending43,rfl⟩

theorem freshOfSafe {i : Nat} (p : i%2048=43) (hs : P53Three.Safe i) :
    Live i ∧ Target i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at p <;> omega
  have off : PhaseSeven.Off i := by unfold PhaseSeven.Off; omega
  have ok : P53Local345.Allowed i :=
    ⟨⟨⟨⟨⟨hu,off,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,
      by unfold P53Local322.Target; omega⟩,by omega,by omega⟩
  obtain ⟨need,cut,_⟩ := P53Local345.admissible ok
  have old : ¬Prior i := fun h => h.elim cut (fun q => q.elim ok.2.1 ok.2.2)
  exact ⟨⟨⟨⟨need,fun h => h.elim old (by unfold Added; omega)⟩,by unfold P53Local29.Target; omega⟩,
    by unfold P53Local376.Target; omega⟩,p⟩

theorem fresh43 (t : Nat) : Live (43+55296*t) ∧ Target (43+55296*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 43 55296 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh2091 (t : Nat) : Live (2091+55296*t) ∧ Target (2091+55296*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 2091 55296 t
    (by unfold P53Three.AffineSafe; decide))

end P53Local43
