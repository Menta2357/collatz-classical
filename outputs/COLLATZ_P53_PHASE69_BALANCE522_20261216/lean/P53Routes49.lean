import P53Rank49

namespace P53Local49
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Local345 (Meet move)
open P53Local376 (joinPaths)
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def Live (i : Nat) := P53Local43.Live i ∧ ¬P53Local43.Target i
def Exterior : Prop := ∀ j, Live j → ¬Target j → Transfer j
def IH (a : Nat) : Prop :=
  ∀ j, Live j → ¬Target j → 4096 * rank j < 729 * rank a → Transfer j

theorem liveSpec (i : Nat) : Live i ↔
    P53Weighted.Need i ∧ ¬(CollatzResidualBase0Rank0P53Phase43.Prior i ∨
       P53Local43.Target i) := by
  constructor
  · rintro ⟨hl,off⟩
    obtain ⟨need,old⟩ := (P53Local43.liveSpec i).mp hl
    exact ⟨need,fun p => p.elim old off⟩
  · rintro ⟨need,no⟩
    exact ⟨(P53Local43.liveSpec i).mpr ⟨need,fun p => no (Or.inl p)⟩,fun p => no (Or.inr p)⟩

def Use (a j : Nat) : Prop :=
  AutoRank.Edge extra j a ∧ ¬P53Local29.Target j ∧ (P53Repair677.Allowed j ∨ Transfer j)

theorem pay {a j : Nat} (ih : IH a) (ok : Use a j) : Transfer j := by
  obtain ⟨edge,no29,⟨allowed,n39,n677⟩|done⟩ := ok
  · obtain ⟨need,cut,_⟩ := P53Local345.admissible allowed
    have old : ¬Prior j := fun h => h.elim cut (fun q => q.elim allowed.2.1 allowed.2.2)
    have live : P53Local376.Live j :=
      ⟨⟨need,fun h => h.elim old (fun q => q.elim n39 n677)⟩,no29⟩
    have hn := noReentry edge
    exact ih j ⟨⟨live,hn.2.2⟩,hn.2.1⟩ hn.1 (contraction (includes edge))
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



theorem path2097_0 (t : Nat) :
    Path (X (2097+6144*t)) 1 (9440+27648*t) 1 1 "O" := by
  have base : Path 6293 1 9440 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (2097+6144*t)=6293+18432*t by unfold X; omega]
  exact liftAffine (z:=9216) base (by decide) (by decide) t

theorem path2097_1 (t : Nat) :
    Path (X (134257+393216*t)) 7 (9440+27648*t) 1 1 "OEEEEEE" := by
  have base : Path 402773 7 9440 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (134257+393216*t)=402773+1179648*t by unfold X; omega]
  exact liftAffine (z:=9216) base (by decide) (by decide) t

theorem path2097_2 (t : Nat) :
    Path (Y (134257+393216*t)) 0 (3624959+10616832*t) 0 0 "" := by
  have base : Path 3624959 0 3624959 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (134257+393216*t)=3624959+10616832*t by unfold Y; omega]
  exact liftAffine (z:=10616832) base (by decide) (by decide) t

theorem path2097_3 (t : Nat) :
    Path (X (1074061+3145728*t)) 3 (3624959+10616832*t) 2 7 "OEO" := by
  have base : Path 3222185 3 3624959 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (1074061+3145728*t)=3222185+9437184*t by unfold X; omega]
  exact liftAffine (z:=1179648) base (by decide) (by decide) t

theorem path2097_4 (t : Nat) :
    Path (Y (1074061+3145728*t)) 19 (3266147+9565938*t) 10 341653 "OOEEOEOOEOOEOOEEOEE" := by
  have base : Path 28999667 19 3266147 10 341653 "OOEEOEOOEOOEOOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1074061+3145728*t)=28999667+84934656*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem path2097_5 (t : Nat) :
    Path (X (8156155+23887872*t)) 14 (3266147+9565938*t) 7 15119 "OOEEOEOOEOEEEO" := by
  have base : Path 24468467 14 3266147 7 15119 "OOEEOEOOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (8156155+23887872*t)=24468467+71663616*t by unfold X; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem path2097_6 (t : Nat) :
    Path (Y (8156155+23887872*t)) 12 (1451621+4251528*t) 3 2081 "OEEOEEEEEEEO" := by
  have base : Path 220216205 12 1451621 3 2081 "OEEOEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (8156155+23887872*t)=220216205+644972544*t by unfold Y; omega]
  exact liftAffine (z:=157464) base (by decide) (by decide) t

theorem path2097_7 (t : Nat) :
    Path (X (75519+221184*t)) 10 (1451621+4251528*t) 8 6305 "OOOOOOOOEE" := by
  have base : Path 226559 10 1451621 8 6305 "OOOOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (75519+221184*t)=226559+663552*t by unfold X; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path2097_8 (t : Nat) :
    Path (Y (75519+221184*t)) 0 (2039033+5971968*t) 0 0 "" := by
  have base : Path 2039033 0 2039033 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (75519+221184*t)=2039033+5971968*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path2097_9 (t : Nat) :
    Path (X (805543+2359296*t)) 5 (2039033+5971968*t) 3 19 "OOOEE" := by
  have base : Path 2416631 5 2039033 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (805543+2359296*t)=2416631+7077888*t by unfold X; omega]
  exact liftAffine (z:=221184) base (by decide) (by decide) t

theorem path2097_10 (t : Nat) :
    Path (Y (805543+2359296*t)) 11 (286739+839808*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 21749681 11 286739 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (805543+2359296*t)=21749681+63700992*t by unfold Y; omega]
  exact liftAffine (z:=31104) base (by decide) (by decide) t

theorem path2097_11 (t : Nat) :
    Path (Y (2097+6144*t)) 4 (286739+839808*t) 4 65 "OOOO" := by
  have base : Path 56639 4 286739 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (2097+6144*t)=56639+165888*t by unfold Y; omega]
  exact liftAffine (z:=10368) base (by decide) (by decide) t

theorem route2097 (t : Nat) : Route (2097+6144*t) 19 (X (2097+6144*t)) 5 := by
  refine Route.step (joinPaths (path2097_0 t) (path2097_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 2097 6144 t 134257 393216
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=0) rfl)
  refine Route.step (joinPaths (path2097_2 t) (path2097_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 2097 6144 t 1074061 3145728
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=1) rfl)
  refine Route.step (joinPaths (path2097_4 t) (path2097_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 2097 6144 t 8156155 23887872
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=2) rfl)
  refine Route.step (joinPaths (path2097_6 t) (path2097_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 2097 6144 t 75519 221184
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=3) rfl)
  refine Route.step (joinPaths (path2097_8 t) (path2097_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 2097 6144 t 805543 2359296
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=4) rfl)
  exact Route.finish (joinPaths (path2097_10 t) (path2097_11 t) (by decide) (by decide))

theorem path98353_0 (t : Nat) :
    Path (X (98353+165888*t)) 1 (442592+746496*t) 1 1 "O" := by
  have base : Path 295061 1 442592 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (98353+165888*t)=295061+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path98353_1 (t : Nat) :
    Path (X (22380945+37748736*t)) 12 (442592+746496*t) 3 233 "OEEEEOEOEEEE" := by
  have base : Path 67142837 12 442592 3 233 "OEEEEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (22380945+37748736*t)=67142837+113246208*t by unfold X; omega]
  exact liftAffine (z:=27648) base (by decide) (by decide) t

theorem path98353_2 (t : Nat) :
    Path (Y (22380945+37748736*t)) 20 (34029443+57395628*t) 10 666953 "OOOOOEEEOEOOEOEEEEEO" := by
  have base : Path 604285535 20 34029443 10 666953 "OOOOOEEEOEOOEOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (22380945+37748736*t)=604285535+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path98353_3 (t : Nat) :
    Path (X (28325883+47775744*t)) 14 (34029443+57395628*t) 8 25901 "OOEEOEOOEOOOEE" := by
  have base : Path 84977651 14 34029443 8 25901 "OOEEOEOOEOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (28325883+47775744*t)=84977651+143327232*t by unfold X; omega]
  exact liftAffine (z:=8748) base (by decide) (by decide) t

theorem path98353_4 (t : Nat) :
    Path (Y (28325883+47775744*t)) 13 (7562099+12754584*t) 4 7267 "OEEOEEEEEEOEO" := by
  have base : Path 764798861 13 7562099 4 7267 "OEEOEEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (28325883+47775744*t)=764798861+1289945088*t by unfold Y; omega]
  exact liftAffine (z:=157464) base (by decide) (by decide) t

theorem path98353_5 (t : Nat) :
    Path (Y (98353+165888*t)) 8 (7562099+12754584*t) 6 665 "OOOOOOEE" := by
  have base : Path 2655551 8 7562099 6 665 "OOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (98353+165888*t)=2655551+4478976*t by unfold Y; omega]
  exact liftAffine (z:=17496) base (by decide) (by decide) t

theorem route98353 (t : Nat) : Route (98353+165888*t) 20 (X (98353+165888*t)) 2 := by
  refine Route.step (joinPaths (path98353_0 t) (path98353_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 98353 165888 t 22380945 37748736
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=5) rfl)
  refine Route.step (joinPaths (path98353_2 t) (path98353_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 98353 165888 t 28325883 47775744
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=6) rfl)
  exact Route.finish (joinPaths (path98353_4 t) (path98353_5 t) (by decide) (by decide))

theorem path49_0 (t : Nat) :
    Path (X (49+18432*t)) 7 (11+3888*t) 2 67 "OEEEEEO" := by
  have base : Path 149 7 11 2 67 "OEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (49+18432*t)=149+55296*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem path49_1 (t : Nat) :
    Path (X (277+98304*t)) 11 (11+3888*t) 3 37 "OEOEOEEEEEE" := by
  have base : Path 833 11 11 3 37 "OEOEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (277+98304*t)=833+294912*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem path49_2 (t : Nat) :
    Path (Y (277+98304*t)) 13 (668+236196*t) 6 5485 "OOEOEEEEOOOEE" := by
  have base : Path 7499 13 668 6 5485 "OOEOEEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (277+98304*t)=7499+2654208*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path49_3 (t : Nat) :
    Path (X (51+18432*t)) 9 (668+236196*t) 7 3031 "OOEOOOOEO" := by
  have base : Path 155 9 668 7 3031 "OOEOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (51+18432*t)=155+55296*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem path49_4 (t : Nat) :
    Path (Y (51+18432*t)) 9 (74+26244*t) 3 169 "OEEEEOOEE" := by
  have base : Path 1397 9 74 3 169 "OEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (51+18432*t)=1397+497664*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path49_5 (t : Nat) :
    Path (X (4953+1769472*t)) 14 (74+26244*t) 4 8675 "OEEOEEEOEEEEEO" := by
  have base : Path 14861 14 74 4 8675 "OEEOEEEOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (4953+1769472*t)=14861+5308416*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path49_6 (t : Nat) :
    Path (Y (4953+1769472*t)) 15 (992+354294*t) 5 4363 "OOOEEOEEEEEEOEE" := by
  have base : Path 133751 15 992 5 4363 "OOOEEOEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (4953+1769472*t)=133751+47775744*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem path49_7 (t : Nat) :
    Path (X (115+41472*t)) 8 (992+354294*t) 6 989 "OOEOOOEO" := by
  have base : Path 347 8 992 6 989 "OOEOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (115+41472*t)=347+124416*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem path49_8 (t : Nat) :
    Path (Y (115+41472*t)) 8 (110+39366*t) 2 35 "OEEEEOEE" := by
  have base : Path 3125 8 110 2 35 "OEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (115+41472*t)=3125+1119744*t by unfold Y; omega]
  exact liftAffine (z:=4374) base (by decide) (by decide) t

theorem path49_9 (t : Nat) :
    Path (X (4363+1572864*t)) 18 (110+39366*t) 7 205823 "OOEEEEOEOEEEOOEEEO" := by
  have base : Path 13091 18 110 7 205823 "OOEEEEOEOEEEOOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (4363+1572864*t)=13091+4718592*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem path49_10 (t : Nat) :
    Path (Y (4363+1572864*t)) 19 (164+59049*t) 6 91723 "OEEOOOEEEEEEEOEEOEE" := by
  have base : Path 117821 19 164 6 91723 "OEEOOOEEEEEEEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (4363+1572864*t)=117821+42467328*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path49_11 (t : Nat) :
    Path (X (1081+393216*t)) 17 (164+59049*t) 8 205363 "OEEOEOEOEEOEOEOEO" := by
  have base : Path 3245 17 164 8 205363 "OEEOEOEOEEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1081+393216*t)=3245+1179648*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem path49_12 (t : Nat) :
    Path (Y (1081+393216*t)) 15 (650+236196*t) 6 7297 "OOOEEEEOEOEEOEE" := by
  have base : Path 29207 15 650 6 7297 "OOOEEEEOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1081+393216*t)=29207+10616832*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path49_13 (t : Nat) :
    Path (X (1617+589824*t)) 14 (650+236196*t) 7 36089 "OEEEEOOOEOEOEO" := by
  have base : Path 4853 14 650 7 36089 "OEEEEOOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1617+589824*t)=4853+1769472*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem path49_14 (t : Nat) :
    Path (Y (1617+589824*t)) 14 (157427+57395628*t) 10 82697 "OOOOOEOOOEEEOO" := by
  have base : Path 43679 14 157427 10 82697 "OOOOOEOOOEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (1617+589824*t)=43679+15925248*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path49_15 (t : Nat) :
    Path (X (7454779+2717908992*t)) 23 (157427+57395628*t) 10 1538005 "OOEEOEEEOOEEOOOEOEOEEEE" := by
  have base : Path 22364339 23 157427 10 1538005 "OOEEOEEEOOEEOOOEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (7454779+2717908992*t)=22364339+8153726976*t by unfold X; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path49_16 (t : Nat) :
    Path (Y (7454779+2717908992*t)) 25 (4373+1594323*t) 6 1101499 "OEEOEEOOEEEEEEOEEEEEOEEEE" := by
  have base : Path 201279053 25 4373 6 1101499 "OEEOEEOOEEEEEEOEEEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (7454779+2717908992*t)=201279053+73383542784*t by unfold Y; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) t

theorem path49_17 (t : Nat) :
    Path (X (1209+442368*t)) 14 (4373+1594323*t) 9 217625 "OEEOEOEEOOOOOO" := by
  have base : Path 3629 14 4373 9 217625 "OEEOEOEEOOOOOO" := by
    unfold Path; decide +kernel
  rw [show X (1209+442368*t)=3629+1327104*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path49_18 (t : Nat) :
    Path (Y (1209+442368*t)) 13 (323+118098*t) 4 313 "OOOEEEEEOEEEE" := by
  have base : Path 32663 13 323 4 313 "OOOEEEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (1209+442368*t)=32663+11943936*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem path49_19 (t : Nat) :
    Path (X (265+98304*t)) 14 (323+118098*t) 8 62915 "OEEOOEOEOEEOOO" := by
  have base : Path 797 14 323 8 62915 "OEEOOEOEOEEOOO" := by
    unfold Path; decide +kernel
  rw [show X (265+98304*t)=797+294912*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem path49_20 (t : Nat) :
    Path (Y (265+98304*t)) 0 (7175+2654208*t) 0 0 "" := by
  have base : Path 7175 0 7175 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (265+98304*t)=7175+2654208*t by unfold Y; omega]
  exact liftAffine (z:=2654208) base (by decide) (by decide) t

theorem path49_21 (t : Nat) :
    Path (X (2125+786432*t)) 3 (7175+2654208*t) 2 7 "OEO" := by
  have base : Path 6377 3 7175 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (2125+786432*t)=6377+2359296*t by unfold X; omega]
  exact liftAffine (z:=294912) base (by decide) (by decide) t

theorem path49_22 (t : Nat) :
    Path (Y (2125+786432*t)) 18 (479+177147*t) 7 44111 "OOEEOEEOOEOEEEEOEE" := by
  have base : Path 57395 18 479 7 44111 "OOEEOEEOOEOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (2125+786432*t)=57395+21233664*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path49_23 (t : Nat) :
    Path (X (271879+100663296*t)) 25 (479+177147*t) 9 18350491 "OOOEEEEOEOEEOEEEOEOEEEEEO" := by
  have base : Path 815639 25 479 9 18350491 "OOOEEEEOEOEEOEEEOEOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (271879+100663296*t)=815639+301989888*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem path49_24 (t : Nat) :
    Path (Y (271879+100663296*t)) 22 (310040+114791256*t) 11 9640469 "OEOEEOOEOEEEOOEOEOEEOO" := by
  have base : Path 7340753 22 310040 11 9640469 "OEOEEOOEOEEEOOEOEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (271879+100663296*t)=7340753+2717908992*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path49_25 (t : Nat) :
    Path (X (3262579+1207959552*t)) 24 (310040+114791256*t) 12 2246741 "OOEOOOEOEEEOOOOEOOEEEEEE" := by
  have base : Path 9787739 24 310040 12 2246741 "OOEOOOEOEEEOOOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (3262579+1207959552*t)=9787739+3623878656*t by unfold X; omega]
  exact liftAffine (z:=216) base (by decide) (by decide) t

theorem path49_26 (t : Nat) :
    Path (Y (3262579+1207959552*t)) 24 (11483+4251528*t) 7 700217 "OEEEEOEEEOOEEEEOOOEEEEEE" := by
  have base : Path 88089653 24 11483 7 700217 "OEEEEOEEEOOEEEEOOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (3262579+1207959552*t)=88089653+32614907904*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem path49_27 (t : Nat) :
    Path (X (152925+56623104*t)) 18 (11483+4251528*t) 8 163655 "OEOOEEOOEOEEOEEEEO" := by
  have base : Path 458777 18 11483 8 163655 "OEOOEEOOEOEEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (152925+56623104*t)=458777+169869312*t by unfold X; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path49_28 (t : Nat) :
    Path (Y (152925+56623104*t)) 14 (20414+7558272*t) 4 14381 "OOEEEEEEEEEOEO" := by
  have base : Path 4128995 14 20414 4 14381 "OOEEEEEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (152925+56623104*t)=4128995+1528823808*t by unfold Y; omega]
  exact liftAffine (z:=93312) base (by decide) (by decide) t

theorem path49_29 (t : Nat) :
    Path (X (203905+75497472*t)) 16 (20414+7558272*t) 7 26825 "OEEEOEOOOEOEEOEE" := by
  have base : Path 611717 16 20414 7 26825 "OEEEOEOOOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (203905+75497472*t)=611717+226492416*t by unfold X; omega]
  exact liftAffine (z:=3456) base (by decide) (by decide) t

theorem path49_30 (t : Nat) :
    Path (Y (203905+75497472*t)) 22 (8612+3188646*t) 8 55793 "OOOOEOEEEOEEOEEOEEEEEE" := by
  have base : Path 5505455 22 8612 8 55793 "OOOOEOEEEOEEOEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (203905+75497472*t)=5505455+2038431744*t by unfold Y; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem path49_31 (t : Nat) :
    Path (Y (49+18432*t)) 10 (8612+3188646*t) 8 7265 "OOOOOOEEOO" := by
  have base : Path 1343 10 8612 8 7265 "OOOOOOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (49+18432*t)=1343+497664*t by unfold Y; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem route49 (t : Nat) : Route (49+18432*t) 25 (X (49+18432*t)) 15 := by
  refine Route.step (joinPaths (path49_0 t) (path49_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 277 98304
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=7) rfl)
  refine Route.step (joinPaths (path49_2 t) (path49_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 51 18432
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=8) rfl)
  refine Route.step (joinPaths (path49_4 t) (path49_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 4953 1769472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=9) rfl)
  refine Route.step (joinPaths (path49_6 t) (path49_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 115 41472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=10) rfl)
  refine Route.step (joinPaths (path49_8 t) (path49_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 4363 1572864
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=11) rfl)
  refine Route.step (joinPaths (path49_10 t) (path49_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 1081 393216
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=12) rfl)
  refine Route.step (joinPaths (path49_12 t) (path49_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 1617 589824
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=13) rfl)
  refine Route.step (joinPaths (path49_14 t) (path49_15 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 7454779 2717908992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=14) rfl)
  refine Route.step (joinPaths (path49_16 t) (path49_17 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 1209 442368
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=15) rfl)
  refine Route.step (joinPaths (path49_18 t) (path49_19 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 265 98304
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=16) rfl)
  refine Route.step (joinPaths (path49_20 t) (path49_21 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 2125 786432
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=17) rfl)
  refine Route.step (joinPaths (path49_22 t) (path49_23 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 271879 100663296
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=18) rfl)
  refine Route.step (joinPaths (path49_24 t) (path49_25 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 3262579 1207959552
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=19) rfl)
  refine Route.step (joinPaths (path49_26 t) (path49_27 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 152925 56623104
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=20) rfl)
  refine Route.step (joinPaths (path49_28 t) (path49_29 t) (by decide) (by decide)) ?_ ?_
  · exact source 49 18432 t 203905 75497472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=21) rfl)
  exact Route.finish (joinPaths (path49_30 t) (path49_31 t) (by decide) (by decide))

theorem path12337_0 (t : Nat) :
    Path (X (12337+18432*t)) 1 (55520+82944*t) 1 1 "O" := by
  have base : Path 37013 1 55520 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (12337+18432*t)=37013+55296*t by unfold X; omega]
  exact liftAffine (z:=27648) base (by decide) (by decide) t

theorem path12337_1 (t : Nat) :
    Path (X (526411+786432*t)) 8 (55520+82944*t) 2 5 "OOEEEEEE" := by
  have base : Path 1579235 8 55520 2 5 "OOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (526411+786432*t)=1579235+2359296*t by unfold X; omega]
  exact liftAffine (z:=9216) base (by decide) (by decide) t

theorem path12337_2 (t : Nat) :
    Path (Y (526411+786432*t)) 15 (76837511+114791256*t) 11 523249 "OEEOOOOOOOOOOEE" := by
  have base : Path 14213117 15 76837511 11 523249 "OEEOOOOOOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (526411+786432*t)=14213117+21233664*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path12337_3 (t : Nat) :
    Path (X (134761381+201326592*t)) 23 (76837511+114791256*t) 13 248565853 "OEOEEEEOEEEEOOOOOOOOOEO" := by
  have base : Path 404284145 23 76837511 13 248565853 "OEOEEEEOEEEEOOOOOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (134761381+201326592*t)=404284145+603979776*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem path12337_4 (t : Nat) :
    Path (Y (134761381+201326592*t)) 23 (8537498+12754584*t) 9 549103 "OOEOOEOEEEOEOEEEOEOEEEE" := by
  have base : Path 3638557307 23 8537498 9 549103 "OOEOOEOEEEOEOEEEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (134761381+201326592*t)=3638557307+5435817984*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path12337_5 (t : Nat) :
    Path (X (4737703+7077888*t)) 15 (8537498+12754584*t) 9 70651 "OOOEEOEOOEOOEEO" := by
  have base : Path 14213111 15 8537498 9 70651 "OOOEEOEOOEOOEEO" := by
    unfold Path; decide +kernel
  rw [show X (4737703+7077888*t)=14213111+21233664*t by unfold X; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path12337_6 (t : Nat) :
    Path (Y (4737703+7077888*t)) 11 (1686419+2519424*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 127918001 11 1686419 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4737703+7077888*t)=127918001+191102976*t by unfold Y; omega]
  exact liftAffine (z:=93312) base (by decide) (by decide) t

theorem path12337_7 (t : Nat) :
    Path (Y (12337+18432*t)) 4 (1686419+2519424*t) 4 65 "OOOO" := by
  have base : Path 333119 4 1686419 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (12337+18432*t)=333119+497664*t by unfold Y; omega]
  exact liftAffine (z:=31104) base (by decide) (by decide) t

theorem route12337 (t : Nat) : Route (12337+18432*t) 23 (X (12337+18432*t)) 3 := by
  refine Route.step (joinPaths (path12337_0 t) (path12337_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 12337 18432 t 526411 786432
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=22) rfl)
  refine Route.step (joinPaths (path12337_2 t) (path12337_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 12337 18432 t 134761381 201326592
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=23) rfl)
  refine Route.step (joinPaths (path12337_4 t) (path12337_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 12337 18432 t 4737703 7077888
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=24) rfl)
  exact Route.finish (joinPaths (path12337_6 t) (path12337_7 t) (by decide) (by decide))

theorem path6193_0 (t : Nat) :
    Path (X (6193+165888*t)) 1 (27872+746496*t) 1 1 "O" := by
  have base : Path 18581 1 27872 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (6193+165888*t)=18581+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path6193_1 (t : Nat) :
    Path (X (132133+3538944*t)) 7 (27872+746496*t) 2 7 "OEOEEEE" := by
  have base : Path 396401 7 27872 2 7 "OEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (132133+3538944*t)=396401+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path6193_2 (t : Nat) :
    Path (Y (132133+3538944*t)) 4 (6020345+161243136*t) 3 23 "OOEO" := by
  have base : Path 3567611 4 6020345 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show Y (132133+3538944*t)=3567611+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path6193_3 (t : Nat) :
    Path (X (2378407+63700992*t)) 5 (6020345+161243136*t) 3 19 "OOOEE" := by
  have base : Path 7135223 5 6020345 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (2378407+63700992*t)=7135223+191102976*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path6193_4 (t : Nat) :
    Path (Y (2378407+63700992*t)) 11 (846611+22674816*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 64217009 11 846611 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (2378407+63700992*t)=64217009+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem path6193_5 (t : Nat) :
    Path (Y (6193+165888*t)) 4 (846611+22674816*t) 4 65 "OOOO" := by
  have base : Path 167231 4 846611 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (6193+165888*t)=167231+4478976*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem route6193 (t : Nat) : Route (6193+165888*t) 11 (X (6193+165888*t)) 2 := by
  refine Route.step (joinPaths (path6193_0 t) (path6193_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 6193 165888 t 132133 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=25) rfl)
  refine Route.step (joinPaths (path6193_2 t) (path6193_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 6193 165888 t 2378407 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=26) rfl)
  exact Route.finish (joinPaths (path6193_4 t) (path6193_5 t) (by decide) (by decide))

theorem path24625_0 (t : Nat) :
    Path (X (24625+165888*t)) 1 (110816+746496*t) 1 1 "O" := by
  have base : Path 73877 1 110816 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (24625+165888*t)=73877+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path24625_1 (t : Nat) :
    Path (X (525349+3538944*t)) 7 (110816+746496*t) 2 7 "OEOEEEE" := by
  have base : Path 1576049 7 110816 2 7 "OEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (525349+3538944*t)=1576049+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path24625_2 (t : Nat) :
    Path (Y (525349+3538944*t)) 4 (23936249+161243136*t) 3 23 "OOEO" := by
  have base : Path 14184443 4 23936249 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show Y (525349+3538944*t)=14184443+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path24625_3 (t : Nat) :
    Path (X (9456295+63700992*t)) 5 (23936249+161243136*t) 3 19 "OOOEE" := by
  have base : Path 28368887 5 23936249 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (9456295+63700992*t)=28368887+191102976*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path24625_4 (t : Nat) :
    Path (Y (9456295+63700992*t)) 11 (3366035+22674816*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 255319985 11 3366035 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (9456295+63700992*t)=255319985+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem path24625_5 (t : Nat) :
    Path (Y (24625+165888*t)) 4 (3366035+22674816*t) 4 65 "OOOO" := by
  have base : Path 664895 4 3366035 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (24625+165888*t)=664895+4478976*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem route24625 (t : Nat) : Route (24625+165888*t) 11 (X (24625+165888*t)) 2 := by
  refine Route.step (joinPaths (path24625_0 t) (path24625_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 24625 165888 t 525349 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=27) rfl)
  refine Route.step (joinPaths (path24625_2 t) (path24625_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 24625 165888 t 9456295 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=28) rfl)
  exact Route.finish (joinPaths (path24625_4 t) (path24625_5 t) (by decide) (by decide))

theorem path43057_0 (t : Nat) :
    Path (X (43057+165888*t)) 1 (193760+746496*t) 1 1 "O" := by
  have base : Path 129173 1 193760 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (43057+165888*t)=129173+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path43057_1 (t : Nat) :
    Path (X (918565+3538944*t)) 7 (193760+746496*t) 2 7 "OEOEEEE" := by
  have base : Path 2755697 7 193760 2 7 "OEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (918565+3538944*t)=2755697+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path43057_2 (t : Nat) :
    Path (Y (918565+3538944*t)) 4 (41852153+161243136*t) 3 23 "OOEO" := by
  have base : Path 24801275 4 41852153 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show Y (918565+3538944*t)=24801275+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path43057_3 (t : Nat) :
    Path (X (16534183+63700992*t)) 5 (41852153+161243136*t) 3 19 "OOOEE" := by
  have base : Path 49602551 5 41852153 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (16534183+63700992*t)=49602551+191102976*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path43057_4 (t : Nat) :
    Path (Y (16534183+63700992*t)) 11 (5885459+22674816*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 446422961 11 5885459 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (16534183+63700992*t)=446422961+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem path43057_5 (t : Nat) :
    Path (Y (43057+165888*t)) 4 (5885459+22674816*t) 4 65 "OOOO" := by
  have base : Path 1162559 4 5885459 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (43057+165888*t)=1162559+4478976*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem route43057 (t : Nat) : Route (43057+165888*t) 11 (X (43057+165888*t)) 2 := by
  refine Route.step (joinPaths (path43057_0 t) (path43057_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 43057 165888 t 918565 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=29) rfl)
  refine Route.step (joinPaths (path43057_2 t) (path43057_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 43057 165888 t 16534183 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=30) rfl)
  exact Route.finish (joinPaths (path43057_4 t) (path43057_5 t) (by decide) (by decide))

theorem path61489_0 (t : Nat) :
    Path (X (61489+165888*t)) 1 (276704+746496*t) 1 1 "O" := by
  have base : Path 184469 1 276704 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (61489+165888*t)=184469+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path61489_1 (t : Nat) :
    Path (X (1311781+3538944*t)) 7 (276704+746496*t) 2 7 "OEOEEEE" := by
  have base : Path 3935345 7 276704 2 7 "OEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (1311781+3538944*t)=3935345+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path61489_2 (t : Nat) :
    Path (Y (1311781+3538944*t)) 4 (59768057+161243136*t) 3 23 "OOEO" := by
  have base : Path 35418107 4 59768057 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show Y (1311781+3538944*t)=35418107+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path61489_3 (t : Nat) :
    Path (X (23612071+63700992*t)) 5 (59768057+161243136*t) 3 19 "OOOEE" := by
  have base : Path 70836215 5 59768057 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (23612071+63700992*t)=70836215+191102976*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path61489_4 (t : Nat) :
    Path (Y (23612071+63700992*t)) 11 (8404883+22674816*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 637525937 11 8404883 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (23612071+63700992*t)=637525937+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem path61489_5 (t : Nat) :
    Path (Y (61489+165888*t)) 4 (8404883+22674816*t) 4 65 "OOOO" := by
  have base : Path 1660223 4 8404883 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (61489+165888*t)=1660223+4478976*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem route61489 (t : Nat) : Route (61489+165888*t) 11 (X (61489+165888*t)) 2 := by
  refine Route.step (joinPaths (path61489_0 t) (path61489_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 61489 165888 t 1311781 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=31) rfl)
  refine Route.step (joinPaths (path61489_2 t) (path61489_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 61489 165888 t 23612071 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=32) rfl)
  exact Route.finish (joinPaths (path61489_4 t) (path61489_5 t) (by decide) (by decide))

theorem path79921_0 (t : Nat) :
    Path (X (79921+165888*t)) 1 (359648+746496*t) 1 1 "O" := by
  have base : Path 239765 1 359648 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (79921+165888*t)=239765+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path79921_1 (t : Nat) :
    Path (X (1704997+3538944*t)) 7 (359648+746496*t) 2 7 "OEOEEEE" := by
  have base : Path 5114993 7 359648 2 7 "OEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (1704997+3538944*t)=5114993+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path79921_2 (t : Nat) :
    Path (Y (1704997+3538944*t)) 4 (77683961+161243136*t) 3 23 "OOEO" := by
  have base : Path 46034939 4 77683961 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show Y (1704997+3538944*t)=46034939+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path79921_3 (t : Nat) :
    Path (X (30689959+63700992*t)) 5 (77683961+161243136*t) 3 19 "OOOEE" := by
  have base : Path 92069879 5 77683961 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (30689959+63700992*t)=92069879+191102976*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path79921_4 (t : Nat) :
    Path (Y (30689959+63700992*t)) 11 (10924307+22674816*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 828628913 11 10924307 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (30689959+63700992*t)=828628913+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem path79921_5 (t : Nat) :
    Path (Y (79921+165888*t)) 4 (10924307+22674816*t) 4 65 "OOOO" := by
  have base : Path 2157887 4 10924307 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (79921+165888*t)=2157887+4478976*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem route79921 (t : Nat) : Route (79921+165888*t) 11 (X (79921+165888*t)) 2 := by
  refine Route.step (joinPaths (path79921_0 t) (path79921_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 79921 165888 t 1704997 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=33) rfl)
  refine Route.step (joinPaths (path79921_2 t) (path79921_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 79921 165888 t 30689959 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=34) rfl)
  exact Route.finish (joinPaths (path79921_4 t) (path79921_5 t) (by decide) (by decide))

theorem path116785_0 (t : Nat) :
    Path (X (116785+165888*t)) 1 (525536+746496*t) 1 1 "O" := by
  have base : Path 350357 1 525536 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (116785+165888*t)=350357+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path116785_1 (t : Nat) :
    Path (X (2491429+3538944*t)) 7 (525536+746496*t) 2 7 "OEOEEEE" := by
  have base : Path 7474289 7 525536 2 7 "OEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (2491429+3538944*t)=7474289+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path116785_2 (t : Nat) :
    Path (Y (2491429+3538944*t)) 4 (113515769+161243136*t) 3 23 "OOEO" := by
  have base : Path 67268603 4 113515769 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show Y (2491429+3538944*t)=67268603+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path116785_3 (t : Nat) :
    Path (X (44845735+63700992*t)) 5 (113515769+161243136*t) 3 19 "OOOEE" := by
  have base : Path 134537207 5 113515769 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (44845735+63700992*t)=134537207+191102976*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path116785_4 (t : Nat) :
    Path (Y (44845735+63700992*t)) 11 (15963155+22674816*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 1210834865 11 15963155 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (44845735+63700992*t)=1210834865+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem path116785_5 (t : Nat) :
    Path (Y (116785+165888*t)) 4 (15963155+22674816*t) 4 65 "OOOO" := by
  have base : Path 3153215 4 15963155 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (116785+165888*t)=3153215+4478976*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem route116785 (t : Nat) : Route (116785+165888*t) 11 (X (116785+165888*t)) 2 := by
  refine Route.step (joinPaths (path116785_0 t) (path116785_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 116785 165888 t 2491429 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=35) rfl)
  refine Route.step (joinPaths (path116785_2 t) (path116785_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 116785 165888 t 44845735 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=36) rfl)
  exact Route.finish (joinPaths (path116785_4 t) (path116785_5 t) (by decide) (by decide))

theorem path135217_0 (t : Nat) :
    Path (X (135217+165888*t)) 1 (608480+746496*t) 1 1 "O" := by
  have base : Path 405653 1 608480 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (135217+165888*t)=405653+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path135217_1 (t : Nat) :
    Path (X (2884645+3538944*t)) 7 (608480+746496*t) 2 7 "OEOEEEE" := by
  have base : Path 8653937 7 608480 2 7 "OEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (2884645+3538944*t)=8653937+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path135217_2 (t : Nat) :
    Path (Y (2884645+3538944*t)) 4 (131431673+161243136*t) 3 23 "OOEO" := by
  have base : Path 77885435 4 131431673 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show Y (2884645+3538944*t)=77885435+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path135217_3 (t : Nat) :
    Path (X (51923623+63700992*t)) 5 (131431673+161243136*t) 3 19 "OOOEE" := by
  have base : Path 155770871 5 131431673 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (51923623+63700992*t)=155770871+191102976*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path135217_4 (t : Nat) :
    Path (Y (51923623+63700992*t)) 11 (18482579+22674816*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 1401937841 11 18482579 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (51923623+63700992*t)=1401937841+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem path135217_5 (t : Nat) :
    Path (Y (135217+165888*t)) 4 (18482579+22674816*t) 4 65 "OOOO" := by
  have base : Path 3650879 4 18482579 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (135217+165888*t)=3650879+4478976*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem route135217 (t : Nat) : Route (135217+165888*t) 11 (X (135217+165888*t)) 2 := by
  refine Route.step (joinPaths (path135217_0 t) (path135217_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 135217 165888 t 2884645 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=37) rfl)
  refine Route.step (joinPaths (path135217_2 t) (path135217_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 135217 165888 t 51923623 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=38) rfl)
  exact Route.finish (joinPaths (path135217_4 t) (path135217_5 t) (by decide) (by decide))

theorem path153649_0 (t : Nat) :
    Path (X (153649+165888*t)) 1 (691424+746496*t) 1 1 "O" := by
  have base : Path 460949 1 691424 1 1 "O" := by
    unfold Path; decide +kernel
  rw [show X (153649+165888*t)=460949+497664*t by unfold X; omega]
  exact liftAffine (z:=248832) base (by decide) (by decide) t

theorem path153649_1 (t : Nat) :
    Path (X (3277861+3538944*t)) 7 (691424+746496*t) 2 7 "OEOEEEE" := by
  have base : Path 9833585 7 691424 2 7 "OEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (3277861+3538944*t)=9833585+10616832*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path153649_2 (t : Nat) :
    Path (Y (3277861+3538944*t)) 4 (149347577+161243136*t) 3 23 "OOEO" := by
  have base : Path 88502267 4 149347577 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show Y (3277861+3538944*t)=88502267+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path153649_3 (t : Nat) :
    Path (X (59001511+63700992*t)) 5 (149347577+161243136*t) 3 19 "OOOEE" := by
  have base : Path 177004535 5 149347577 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show X (59001511+63700992*t)=177004535+191102976*t by unfold X; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path153649_4 (t : Nat) :
    Path (Y (59001511+63700992*t)) 11 (21002003+22674816*t) 3 85 "OEOEEEOEEEE" := by
  have base : Path 1593040817 11 21002003 3 85 "OEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (59001511+63700992*t)=1593040817+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=839808) base (by decide) (by decide) t

theorem path153649_5 (t : Nat) :
    Path (Y (153649+165888*t)) 4 (21002003+22674816*t) 4 65 "OOOO" := by
  have base : Path 4148543 4 21002003 4 65 "OOOO" := by
    unfold Path; decide +kernel
  rw [show Y (153649+165888*t)=4148543+4478976*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem route153649 (t : Nat) : Route (153649+165888*t) 11 (X (153649+165888*t)) 2 := by
  refine Route.step (joinPaths (path153649_0 t) (path153649_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 153649 165888 t 3277861 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=39) rfl)
  refine Route.step (joinPaths (path153649_2 t) (path153649_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 153649 165888 t 59001511 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=40) rfl)
  exact Route.finish (joinPaths (path153649_4 t) (path153649_5 t) (by decide) (by decide))

end P53Local49
