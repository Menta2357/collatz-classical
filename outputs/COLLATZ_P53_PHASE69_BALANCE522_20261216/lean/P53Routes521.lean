import P53Rank521

namespace P53Local521
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Local345 (Meet move)
open P53Local376 (joinPaths)
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def Live (i : Nat) := P53Local49.Live i ∧ ¬P53Local49.Target i
def Exterior : Prop := ∀ j, Live j → ¬Target j → Transfer j
def IH (a : Nat) : Prop :=
  ∀ j, Live j → ¬Target j → 4096 * rank j < 729 * rank a → Transfer j

theorem liveSpec (i : Nat) : Live i ↔
    P53Weighted.Need i ∧ ¬(CollatzResidualBase0Rank0P53Phase49.Prior i ∨
       P53Local49.Target i) := by
  constructor
  · rintro ⟨hl,off⟩
    obtain ⟨need,old⟩ := (P53Local49.liveSpec i).mp hl
    exact ⟨need,fun p => p.elim old off⟩
  · rintro ⟨need,no⟩
    exact ⟨(P53Local49.liveSpec i).mpr ⟨need,fun p => no (Or.inl p)⟩,fun p => no (Or.inr p)⟩

def Use (a j : Nat) : Prop :=
  AutoRank.Edge extra j a ∧ ¬P53Local29.Target j ∧ (P53Repair677.Allowed j ∨ Transfer j)

theorem pay {a j : Nat} (ih : IH a) (ok : Use a j) : Transfer j := by
  obtain ⟨edge,no29,⟨allowed,n39,n677⟩|done⟩ := ok
  · obtain ⟨need,cut,_⟩ := P53Local345.admissible allowed
    have old : ¬Prior j := fun h => h.elim cut (fun q => q.elim allowed.2.1 allowed.2.2)
    have live : P53Local376.Live j :=
      ⟨⟨need,fun h => h.elim old (fun q => q.elim n39 n677)⟩,no29⟩
    have hn := noReentry edge
    exact ih j ⟨⟨⟨live,hn.2.2.2⟩,hn.2.2.1⟩,hn.2.1⟩ hn.1 (contraction (includes edge))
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




theorem path451_0 (t : Nat) :
    Path (X (451+576*t)) 2 (3050+3888*t) 2 5 "OO" := by
  have base : Path 1355 2 3050 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (451+576*t)=1355+1728*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem path451_1 (t : Nat) :
    Path (X (38557+49152*t)) 10 (3050+3888*t) 3 29 "OEOOEEEEEE" := by
  have base : Path 115673 10 3050 3 29 "OEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (38557+49152*t)=115673+147456*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem path451_2 (t : Nat) :
    Path (Y (38557+49152*t)) 4 (585596+746496*t) 2 5 "OOEE" := by
  have base : Path 1041059 4 585596 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show Y (38557+49152*t)=1041059+1327104*t by unfold Y; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path451_3 (t : Nat) :
    Path (X (173509+221184*t)) 3 (585596+746496*t) 2 7 "OEO" := by
  have base : Path 520529 3 585596 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (173509+221184*t)=520529+663552*t by unfold X; omega]
  exact liftAffine (z:=82944) base (by decide) (by decide) t

theorem path451_4 (t : Nat) :
    Path (Y (173509+221184*t)) 0 (4684763+5971968*t) 0 0 "" := by
  have base : Path 4684763 0 4684763 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (173509+221184*t)=4684763+5971968*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path451_5 (t : Nat) :
    Path (X (1388077+1769472*t)) 3 (4684763+5971968*t) 2 7 "OEO" := by
  have base : Path 4164233 3 4684763 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (1388077+1769472*t)=4164233+5308416*t by unfold X; omega]
  exact liftAffine (z:=663552) base (by decide) (by decide) t

theorem path451_6 (t : Nat) :
    Path (Y (1388077+1769472*t)) 0 (37478099+47775744*t) 0 0 "" := by
  have base : Path 37478099 0 37478099 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (1388077+1769472*t)=37478099+47775744*t by unfold Y; omega]
  exact liftAffine (z:=47775744) base (by decide) (by decide) t

theorem path451_7 (t : Nat) :
    Path (X (12492699+15925248*t)) 0 (37478099+47775744*t) 0 0 "" := by
  have base : Path 37478099 0 37478099 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (12492699+15925248*t)=37478099+47775744*t by unfold X; omega]
  exact liftAffine (z:=47775744) base (by decide) (by decide) t

theorem path451_8 (t : Nat) :
    Path (Y (12492699+15925248*t)) 15 (22512251+28697814*t) 7 13777 "OEEOEOOOEOEEOEE" := by
  have base : Path 337302893 15 22512251 7 13777 "OEEOEOOOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (12492699+15925248*t)=337302893+429981696*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem path451_9 (t : Nat) :
    Path (X (1421391517+1811939328*t)) 25 (22512251+28697814*t) 11 65806141 "OEOOEEEEEEEOEOOEOEOEOEOEO" := by
  have base : Path 4264174553 25 22512251 11 65806141 "OEOOEEEEEEEOEOOEOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1421391517+1811939328*t)=4264174553+5435817984*t by unfold X; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem path451_10 (t : Nat) :
    Path (Y (1421391517+1811939328*t)) 13 (10245574676+13060694016*t) 7 14719 "OOEEEEOOOOOEE" := by
  have base : Path 38377570979 13 10245574676 7 14719 "OOEEEEOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1421391517+1811939328*t)=38377570979+48922361856*t by unfold Y; omega]
  exact liftAffine (z:=5971968) base (by decide) (by decide) t

theorem path451_11 (t : Nat) :
    Path (X (57566356465+73383542784*t)) 12 (10245574676+13060694016*t) 5 9425 "OEEEEEEOOOEO" := by
  have base : Path 172699069397 12 10245574676 5 9425 "OEEEEEEOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (57566356465+73383542784*t)=172699069397+220150628352*t by unfold X; omega]
  exact liftAffine (z:=53747712) base (by decide) (by decide) t

theorem path451_12 (t : Nat) :
    Path (Y (57566356465+73383542784*t)) 0 (1554291624575+1981355655168*t) 0 0 "" := by
  have base : Path 1554291624575 0 1554291624575 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (57566356465+73383542784*t)=1554291624575+1981355655168*t by unfold Y; omega]
  exact liftAffine (z:=1981355655168) base (by decide) (by decide) t

theorem path451_13 (t : Nat) :
    Path (X (921061703451+1174136684544*t)) 4 (1554291624575+1981355655168*t) 2 5 "OOEE" := by
  have base : Path 2763185110355 4 1554291624575 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (921061703451+1174136684544*t)=2763185110355+3522410053632*t by unfold X; omega]
  exact liftAffine (z:=220150628352) base (by decide) (by decide) t

theorem path451_14 (t : Nat) :
    Path (Y (921061703451+1174136684544*t)) 17 (1244837322857+1586874322944*t) 8 147187 "OEEOEOOEOOEEEEOEO" := by
  have base : Path 24868665993197 17 1244837322857 8 147187 "OEEOEOOEOOEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (921061703451+1174136684544*t)=24868665993197+31701690482688*t by unfold Y; omega]
  exact liftAffine (z:=241864704) base (by decide) (by decide) t

theorem path451_15 (t : Nat) :
    Path (X (129524302047+165112971264*t)) 11 (1244837322857+1586874322944*t) 8 6913 "OOOOOEOOOEE" := by
  have base : Path 388572906143 11 1244837322857 8 6913 "OOOOOEOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (129524302047+165112971264*t)=388572906143+495338913792*t by unfold X; omega]
  exact liftAffine (z:=241864704) base (by decide) (by decide) t

theorem path451_16 (t : Nat) :
    Path (Y (129524302047+165112971264*t)) 0 (3497156155289+4458050224128*t) 0 0 "" := by
  have base : Path 3497156155289 0 3497156155289 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (129524302047+165112971264*t)=3497156155289+4458050224128*t by unfold Y; omega]
  exact liftAffine (z:=4458050224128) base (by decide) (by decide) t

theorem path451_17 (t : Nat) :
    Path (X (690796277587+880602513408*t)) 4 (3497156155289+4458050224128*t) 3 23 "OOEO" := by
  have base : Path 2072388832763 4 3497156155289 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (690796277587+880602513408*t)=2072388832763+2641807540224*t by unfold X; omega]
  exact liftAffine (z:=165112971264) base (by decide) (by decide) t

theorem path451_18 (t : Nat) :
    Path (Y (690796277587+880602513408*t)) 14 (276630516191+352638738432*t) 5 20177 "OEEEEEEOOEEOEO" := by
  have base : Path 18651499494869 14 276630516191 5 20177 "OEEEEEEOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (690796277587+880602513408*t)=18651499494869+23776267862016*t by unfold Y; omega]
  exact liftAffine (z:=1451188224) base (by decide) (by decide) t

theorem path451_19 (t : Nat) :
    Path (X (92210172063+117546246144*t)) 0 (276630516191+352638738432*t) 0 0 "" := by
  have base : Path 276630516191 0 276630516191 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (92210172063+117546246144*t)=276630516191+352638738432*t by unfold X; omega]
  exact liftAffine (z:=352638738432) base (by decide) (by decide) t

theorem path451_20 (t : Nat) :
    Path (Y (92210172063+117546246144*t)) 13 (221554298918+282429536481*t) 6 5647 "OEOOEEEEOOOEE" := by
  have base : Path 2489674645721 13 221554298918 6 5647 "OEOOEEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (92210172063+117546246144*t)=2489674645721+3173748645888*t by unfold Y; omega]
  exact liftAffine (z:=387420489) base (by decide) (by decide) t

theorem path451_21 (t : Nat) :
    Path (X (172699069395+220150628352*t)) 25 (221554298918+282429536481*t) 15 116802967 "OOEOOEOEOOOOEEOEOEEEOOOEO" := by
  have base : Path 518097208187 25 221554298918 15 116802967 "OOEOOEOEOOOOEEOEOEEEOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (172699069395+220150628352*t)=518097208187+660451885056*t by unfold X; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem path451_22 (t : Nat) :
    Path (Y (172699069395+220150628352*t)) 9 (27321532463+34828517376*t) 1 1 "OEEEEEEEE" := by
  have base : Path 4662874873685 9 27321532463 1 1 "OEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (172699069395+220150628352*t)=4662874873685+5944066965504*t by unfold Y; omega]
  exact liftAffine (z:=11609505792) base (by decide) (by decide) t

theorem path451_23 (t : Nat) :
    Path (X (4797196371+6115295232*t)) 7 (27321532463+34828517376*t) 5 319 "OOEOOEO" := by
  have base : Path 14391589115 7 27321532463 5 319 "OOEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (4797196371+6115295232*t)=14391589115+18345885696*t by unfold X; omega]
  exact liftAffine (z:=143327232) base (by decide) (by decide) t

theorem path451_24 (t : Nat) :
    Path (Y (4797196371+6115295232*t)) 10 (1138397186+1451188224*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 129524302037 10 1138397186 2 131 "OEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (4797196371+6115295232*t)=129524302037+165112971264*t by unfold Y; omega]
  exact liftAffine (z:=161243136) base (by decide) (by decide) t

theorem path451_25 (t : Nat) :
    Path (X (4264174545+5435817984*t)) 13 (1138397186+1451188224*t) 6 16339 "OEEEEOOEEOOEO" := by
  have base : Path 12792523637 13 1138397186 6 16339 "OEEEEOOEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (4264174545+5435817984*t)=12792523637+16307453952*t by unfold X; omega]
  exact liftAffine (z:=1990656) base (by decide) (by decide) t

theorem path451_26 (t : Nat) :
    Path (Y (4264174545+5435817984*t)) 12 (61473447938+78364164096*t) 7 2603 "OOOOOEOEEOEE" := by
  have base : Path 115132712735 12 61473447938 7 2603 "OOOOOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (4264174545+5435817984*t)=115132712735+146767085568*t by unfold Y; omega]
  exact liftAffine (z:=35831808) base (by decide) (by decide) t

theorem path451_27 (t : Nat) :
    Path (X (115132712733+146767085568*t)) 12 (61473447938+78364164096*t) 6 5519 "OEOOEEEOEOEO" := by
  have base : Path 345398138201 12 61473447938 6 5519 "OEOOEEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (115132712733+146767085568*t)=345398138201+440301256704*t by unfold X; omega]
  exact liftAffine (z:=107495424) base (by decide) (by decide) t

theorem path451_28 (t : Nat) :
    Path (Y (115132712733+146767085568*t)) 9 (163929194498+208971104256*t) 3 79 "OOEEEEOEE" := by
  have base : Path 3108583243811 9 163929194498 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (115132712733+146767085568*t)=3108583243811+3962711310336*t by unfold Y; omega]
  exact liftAffine (z:=7739670528) base (by decide) (by decide) t

theorem path451_29 (t : Nat) :
    Path (X (51170094547+65229815808*t)) 11 (163929194498+208971104256*t) 7 4663 "OOEOOEOEOEO" := by
  have base : Path 153510283643 11 163929194498 7 4663 "OOEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (51170094547+65229815808*t)=153510283643+195689447424*t by unfold X; omega]
  exact liftAffine (z:=95551488) base (by decide) (by decide) t

theorem path451_30 (t : Nat) :
    Path (Y (51170094547+65229815808*t)) 27 (30881+39366*t) 1 1 "OEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have base : Path 1381592552789 27 30881 1 1 "OEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (51170094547+65229815808*t)=1381592552789+1761205026816*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem path451_31 (t : Nat) :
    Path (X (115665+147456*t)) 13 (30881+39366*t) 6 16339 "OEEEEOOEEOOEO" := by
  have base : Path 346997 13 30881 6 16339 "OEEEEOOEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (115665+147456*t)=346997+442368*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem path451_32 (t : Nat) :
    Path (Y (115665+147456*t)) 12 (1667468+2125764*t) 7 2603 "OOOOOEOEEOEE" := by
  have base : Path 3122975 12 1667468 7 2603 "OOOOOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (115665+147456*t)=3122975+3981312*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path451_33 (t : Nat) :
    Path (X (3122973+3981312*t)) 12 (1667468+2125764*t) 6 5519 "OEOOEEEOEOEO" := by
  have base : Path 9368921 12 1667468 6 5519 "OEOOEEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (3122973+3981312*t)=9368921+11943936*t by unfold X; omega]
  exact liftAffine (z:=2916) base (by decide) (by decide) t

theorem path451_34 (t : Nat) :
    Path (Y (3122973+3981312*t)) 9 (4446578+5668704*t) 3 79 "OOEEEEOEE" := by
  have base : Path 84320291 9 4446578 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (3122973+3981312*t)=84320291+107495424*t by unfold Y; omega]
  exact liftAffine (z:=209952) base (by decide) (by decide) t

theorem path451_35 (t : Nat) :
    Path (X (1387987+1769472*t)) 11 (4446578+5668704*t) 7 4663 "OOEOOEOEOEO" := by
  have base : Path 4163963 11 4446578 7 4663 "OOEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1387987+1769472*t)=4163963+5308416*t by unfold X; omega]
  exact liftAffine (z:=2592) base (by decide) (by decide) t

theorem path451_36 (t : Nat) :
    Path (Y (1387987+1769472*t)) 15 (3431+4374*t) 1 1 "OEEEEEEEEEEEEEE" := by
  have base : Path 37475669 15 3431 1 1 "OEEEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (1387987+1769472*t)=37475669+47775744*t by unfold Y; omega]
  exact liftAffine (z:=1458) base (by decide) (by decide) t

theorem path451_37 (t : Nat) :
    Path (Y (451+576*t)) 5 (3431+4374*t) 2 19 "OEEEO" := by
  have base : Path 12197 5 3431 2 19 "OEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (451+576*t)=12197+15552*t by unfold Y; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem route451 (t : Nat) : Route (451+576*t) 27 (X (451+576*t)) 18 := by
  refine Route.step (joinPaths (path451_0 t) (path451_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 38557 49152
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=0) rfl)
  refine Route.step (joinPaths (path451_2 t) (path451_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 173509 221184
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=1) rfl)
  refine Route.step (joinPaths (path451_4 t) (path451_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 1388077 1769472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=2) rfl)
  refine Route.step (joinPaths (path451_6 t) (path451_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 12492699 15925248
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=3) rfl)
  refine Route.step (joinPaths (path451_8 t) (path451_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 1421391517 1811939328
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=4) rfl)
  refine Route.step (joinPaths (path451_10 t) (path451_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 57566356465 73383542784
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=5) rfl)
  refine Route.step (joinPaths (path451_12 t) (path451_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 921061703451 1174136684544
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=6) rfl)
  refine Route.step (joinPaths (path451_14 t) (path451_15 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 129524302047 165112971264
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=7) rfl)
  refine Route.step (joinPaths (path451_16 t) (path451_17 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 690796277587 880602513408
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=8) rfl)
  refine Route.step (joinPaths (path451_18 t) (path451_19 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 92210172063 117546246144
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=17) rfl)
  refine Route.step (joinPaths (path451_20 t) (path451_21 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 172699069395 220150628352
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=9) rfl)
  refine Route.step (joinPaths (path451_22 t) (path451_23 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 4797196371 6115295232
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=10) rfl)
  refine Route.step (joinPaths (path451_24 t) (path451_25 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 4264174545 5435817984
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=11) rfl)
  refine Route.step (joinPaths (path451_26 t) (path451_27 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 115132712733 146767085568
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=12) rfl)
  refine Route.step (joinPaths (path451_28 t) (path451_29 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 51170094547 65229815808
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=13) rfl)
  refine Route.step (joinPaths (path451_30 t) (path451_31 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 115665 147456
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=14) rfl)
  refine Route.step (joinPaths (path451_32 t) (path451_33 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 3122973 3981312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=15) rfl)
  refine Route.step (joinPaths (path451_34 t) (path451_35 t) (by decide) (by decide)) ?_ ?_
  · exact source 451 576 t 1387987 1769472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=16) rfl)
  exact Route.finish (joinPaths (path451_36 t) (path451_37 t) (by decide) (by decide))

theorem path55_0 (t : Nat) :
    Path (X (55+6144*t)) 9 (719+78732*t) 7 2899 "OOOEOOEOO" := by
  have base : Path 167 9 719 7 2899 "OOOEOOEOO" := by
    unfold Path; decide +kernel
  rw [show X (55+6144*t)=167+18432*t by unfold X; omega]
  exact liftAffine (z:=36) base (by decide) (by decide) t

theorem path55_1 (t : Nat) :
    Path (X (21543+2359296*t)) 16 (719+78732*t) 6 4385 "OOOEEOEEEOEOEEEE" := by
  have base : Path 64631 16 719 6 4385 "OOOEEOEEEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (21543+2359296*t)=64631+7077888*t by unfold X; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

theorem path55_2 (t : Nat) :
    Path (Y (21543+2359296*t)) 18 (4853+531441*t) 7 48485 "OEOEEEOOOEOEEEEOEE" := by
  have base : Path 581681 18 4853 7 48485 "OEOEEEOOOEOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (21543+2359296*t)=581681+63700992*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path55_3 (t : Nat) :
    Path (X (5383+589824*t)) 16 (4853+531441*t) 9 146075 "OOOEEEEOOOOEEOEO" := by
  have base : Path 16151 16 4853 9 146075 "OOOEEEEOOOOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (5383+589824*t)=16151+1769472*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path55_4 (t : Nat) :
    Path (Y (5383+589824*t)) 16 (539+59049*t) 5 1181 "OEOEEOOEEOEEEEEE" := by
  have base : Path 145361 16 539 5 1181 "OEOEEOOEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (5383+589824*t)=145361+15925248*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path55_5 (t : Nat) :
    Path (X (1789+196608*t)) 16 (539+59049*t) 8 97895 "OEOOEOOEEOEEEEOO" := by
  have base : Path 5369 16 539 8 97895 "OEOOEOOEEOEEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (1789+196608*t)=5369+589824*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem path55_6 (t : Nat) :
    Path (Y (1789+196608*t)) 16 (1613+177147*t) 7 27167 "OOEEEOOOEEEEOOEE" := by
  have base : Path 48323 16 1613 7 27167 "OOEEEOOOEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1789+196608*t)=48323+5308416*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path55_7 (t : Nat) :
    Path (X (10725+1179648*t)) 17 (1613+177147*t) 8 305839 "OEOEEEOEEOEOEOOEO" := by
  have base : Path 32177 17 1613 8 305839 "OEOEEEOEEOEOEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (10725+1179648*t)=32177+3538944*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path55_8 (t : Nat) :
    Path (Y (10725+1179648*t)) 14 (38657+4251528*t) 7 12023 "OOEOOEEEEOOOEE" := by
  have base : Path 289595 14 38657 7 12023 "OOEOOEEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (10725+1179648*t)=289595+31850496*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem path55_9 (t : Nat) :
    Path (X (7635+839808*t)) 4 (38657+4251528*t) 3 23 "OOEO" := by
  have base : Path 22907 4 38657 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (7635+839808*t)=22907+2519424*t by unfold X; omega]
  exact liftAffine (z:=157464) base (by decide) (by decide) t

theorem path55_10 (t : Nat) :
    Path (Y (7635+839808*t)) 7 (4832+531441*t) 1 1 "OEEEEEE" := by
  have base : Path 206165 7 4832 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (7635+839808*t)=206165+22674816*t by unfold Y; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) t

theorem path55_11 (t : Nat) :
    Path (X (12061+1327104*t)) 14 (4832+531441*t) 7 30893 "OEOOEEEOEOEEOO" := by
  have base : Path 36185 14 4832 7 30893 "OEOOEEEOEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (12061+1327104*t)=36185+3981312*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path55_12 (t : Nat) :
    Path (Y (12061+1327104*t)) 9 (17174+1889568*t) 3 79 "OOEEEEOEE" := by
  have base : Path 325667 9 17174 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (12061+1327104*t)=325667+35831808*t by unfold Y; omega]
  exact liftAffine (z:=69984) base (by decide) (by decide) t

theorem path55_13 (t : Nat) :
    Path (X (85767+9437184*t)) 15 (17174+1889568*t) 7 35971 "OOOEEEEOOEEEOEO" := by
  have base : Path 257303 15 17174 7 35971 "OOOEEEEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (85767+9437184*t)=257303+28311552*t by unfold X; omega]
  exact liftAffine (z:=864) base (by decide) (by decide) t

theorem path55_14 (t : Nat) :
    Path (Y (85767+9437184*t)) 20 (1610+177147*t) 6 40919 "OEOEEOOEEEEOEEEOEEEE" := by
  have base : Path 2315729 20 1610 6 40919 "OEOEEOOEEEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (85767+9437184*t)=2315729+254803968*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path55_15 (t : Nat) :
    Path (Y (55+6144*t)) 11 (1610+177147*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 1505 11 1610 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (55+6144*t)=1505+165888*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem route55 (t : Nat) : Route (55+6144*t) 20 (X (55+6144*t)) 7 := by
  refine Route.step (joinPaths (path55_0 t) (path55_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 55 6144 t 21543 2359296
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=18) rfl)
  refine Route.step (joinPaths (path55_2 t) (path55_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 55 6144 t 5383 589824
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=19) rfl)
  refine Route.step (joinPaths (path55_4 t) (path55_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 55 6144 t 1789 196608
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=20) rfl)
  refine Route.step (joinPaths (path55_6 t) (path55_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 55 6144 t 10725 1179648
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=21) rfl)
  refine Route.step (joinPaths (path55_8 t) (path55_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 55 6144 t 7635 839808
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=22) rfl)
  refine Route.step (joinPaths (path55_10 t) (path55_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 55 6144 t 12061 1327104
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=23) rfl)
  refine Route.step (joinPaths (path55_12 t) (path55_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 55 6144 t 85767 9437184
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=24) rfl)
  exact Route.finish (joinPaths (path55_14 t) (path55_15 t) (by decide) (by decide))

theorem path45111_0 (t : Nat) :
    Path (X (45111+55296*t)) 5 (342569+419904*t) 4 73 "OOOEO" := by
  have base : Path 135335 5 342569 4 73 "OOOEO" := by
    unfold Path; decide +kernel
  rw [show X (45111+55296*t)=135335+165888*t by unfold X; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem path45111_1 (t : Nat) :
    Path (X (7699101+9437184*t)) 14 (342569+419904*t) 5 5381 "OEOOEEEEEEOOEE" := by
  have base : Path 23097305 14 342569 5 5381 "OEOOEEEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show X (7699101+9437184*t)=23097305+28311552*t by unfold X; omega]
  exact liftAffine (z:=1728) base (by decide) (by decide) t

theorem path45111_2 (t : Nat) :
    Path (Y (7699101+9437184*t)) 18 (1734254+2125764*t) 7 21887 "OOEEEEOOOOEEEOEEEE" := by
  have base : Path 207875747 18 1734254 7 21887 "OOEEEEOOOOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (7699101+9437184*t)=207875747+254803968*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path45111_3 (t : Nat) :
    Path (X (721789+884736*t)) 13 (1734254+2125764*t) 8 22759 "OEOOEOOOEEEOO" := by
  have base : Path 2165369 13 1734254 8 22759 "OEOOEOOOEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (721789+884736*t)=2165369+2654208*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path45111_4 (t : Nat) :
    Path (Y (721789+884736*t)) 15 (144521+177147*t) 5 1639 "OOEEEOOEEEOEEEE" := by
  have base : Path 19488323 15 144521 5 1639 "OOEEEOOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (721789+884736*t)=19488323+23887872*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path45111_5 (t : Nat) :
    Path (X (2887129+3538944*t)) 17 (144521+177147*t) 7 198769 "OEEOEEEEEOOEOOEEO" := by
  have base : Path 8661389 17 144521 7 198769 "OEEOEEEEEOOEOOEEO" := by
    unfold Path; decide +kernel
  rw [show X (2887129+3538944*t)=8661389+10616832*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path45111_6 (t : Nat) :
    Path (Y (2887129+3538944*t)) 5 (65772425+80621568*t) 3 19 "OOOEE" := by
  have base : Path 77952503 5 65772425 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (2887129+3538944*t)=77952503+95551488*t by unfold Y; omega]
  exact liftAffine (z:=2985984) base (by decide) (by decide) t

theorem path45111_7 (t : Nat) :
    Path (X (12992083+15925248*t)) 4 (65772425+80621568*t) 3 23 "OOEO" := by
  have base : Path 38976251 4 65772425 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (12992083+15925248*t)=38976251+47775744*t by unfold X; omega]
  exact liftAffine (z:=2985984) base (by decide) (by decide) t

theorem path45111_8 (t : Nat) :
    Path (Y (12992083+15925248*t)) 14 (578078+708588*t) 3 905 "OEEEEEEOEOEEEE" := by
  have base : Path 350786261 14 578078 3 905 "OEEEEEEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (12992083+15925248*t)=350786261+429981696*t by unfold Y; omega]
  exact liftAffine (z:=26244) base (by decide) (by decide) t

theorem path45111_9 (t : Nat) :
    Path (X (2887125+3538944*t)) 15 (578078+708588*t) 7 28405 "OEOEOEOOEEEOEEO" := by
  have base : Path 8661377 15 578078 7 28405 "OEOEOEOOEEEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (2887125+3538944*t)=8661377+10616832*t by unfold X; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path45111_10 (t : Nat) :
    Path (Y (2887125+3538944*t)) 11 (27747704+34012224*t) 6 1837 "OOEOEEOOOEE" := by
  have base : Path 77952395 11 27747704 6 1837 "OOEOEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (2887125+3538944*t)=77952395+95551488*t by unfold Y; omega]
  exact liftAffine (z:=46656) base (by decide) (by decide) t

theorem path45111_11 (t : Nat) :
    Path (X (11548501+14155776*t)) 13 (27747704+34012224*t) 8 32863 "OEOEOEOEOOOEO" := by
  have base : Path 34645505 13 27747704 8 32863 "OEOEOEOEOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (11548501+14155776*t)=34645505+42467328*t by unfold X; omega]
  exact liftAffine (z:=5184) base (by decide) (by decide) t

theorem path45111_12 (t : Nat) :
    Path (Y (11548501+14155776*t)) 16 (10405388+12754584*t) 7 28679 "OOEOEEOEEOEEOOEE" := by
  have base : Path 311809547 16 10405388 7 28679 "OOEOEEOEEOEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (11548501+14155776*t)=311809547+382205952*t by unfold Y; omega]
  exact liftAffine (z:=5832) base (by decide) (by decide) t

theorem path45111_13 (t : Nat) :
    Path (X (5132665+6291456*t)) 18 (10405388+12754584*t) 11 1057313 "OEEOEOOOOOOEOEEOEO" := by
  have base : Path 15397997 18 10405388 11 1057313 "OEEOEOOOOOOEOEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (5132665+6291456*t)=15397997+18874368*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem path45111_14 (t : Nat) :
    Path (Y (5132665+6291456*t)) 17 (6936923+8503056*t) 8 33481 "OOOEEEOOOOEEEEOEE" := by
  have base : Path 138581975 17 6936923 8 33481 "OOOEEEOOOOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (5132665+6291456*t)=138581975+169869312*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem path45111_15 (t : Nat) :
    Path (X (2887123+3538944*t)) 13 (6936923+8503056*t) 8 18085 "OOEOOEOEOEOEO" := by
  have base : Path 8661371 13 6936923 8 18085 "OOEOOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (2887123+3538944*t)=8661371+10616832*t by unfold X; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem path45111_16 (t : Nat) :
    Path (Y (2887123+3538944*t)) 14 (42821+52488*t) 2 8195 "OEEEEEEEEEEEEO" := by
  have base : Path 77952341 14 42821 2 8195 "OEEEEEEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (2887123+3538944*t)=77952341+95551488*t by unfold Y; omega]
  exact liftAffine (z:=5832) base (by decide) (by decide) t

theorem path45111_17 (t : Nat) :
    Path (X (1443577+1769472*t)) 13 (42821+52488*t) 4 259 "OEEOEOOEEEEEE" := by
  have base : Path 4330733 13 42821 4 259 "OEEOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (1443577+1769472*t)=4330733+5308416*t by unfold X; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path45111_18 (t : Nat) :
    Path (Y (1443577+1769472*t)) 11 (1541555+1889568*t) 4 121 "OOOEEEOEEEE" := by
  have base : Path 38976599 11 1541555 4 121 "OOOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (1443577+1769472*t)=38976599+47775744*t by unfold Y; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path45111_19 (t : Nat) :
    Path (Y (45111+55296*t)) 6 (1541555+1889568*t) 4 143 "OEOEOO" := by
  have base : Path 1218017 6 1541555 4 143 "OEOEOO" := by
    unfold Path; decide +kernel
  rw [show Y (45111+55296*t)=1218017+1492992*t by unfold Y; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem route45111 (t : Nat) : Route (45111+55296*t) 18 (X (45111+55296*t)) 9 := by
  refine Route.step (joinPaths (path45111_0 t) (path45111_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 7699101 9437184
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=25) rfl)
  refine Route.step (joinPaths (path45111_2 t) (path45111_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 721789 884736
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=26) rfl)
  refine Route.step (joinPaths (path45111_4 t) (path45111_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 2887129 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=27) rfl)
  refine Route.step (joinPaths (path45111_6 t) (path45111_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 12992083 15925248
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=28) rfl)
  refine Route.step (joinPaths (path45111_8 t) (path45111_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 2887125 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=29) rfl)
  refine Route.step (joinPaths (path45111_10 t) (path45111_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 11548501 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=30) rfl)
  refine Route.step (joinPaths (path45111_12 t) (path45111_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 5132665 6291456
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=31) rfl)
  refine Route.step (joinPaths (path45111_14 t) (path45111_15 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 2887123 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=32) rfl)
  refine Route.step (joinPaths (path45111_16 t) (path45111_17 t) (by decide) (by decide)) ?_ ?_
  · exact source 45111 55296 t 1443577 1769472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=33) rfl)
  exact Route.finish (joinPaths (path45111_18 t) (path45111_19 t) (by decide) (by decide))

theorem path2103_0 (t : Nat) :
    Path (X (2103+55296*t)) 2 (14201+373248*t) 2 5 "OO" := by
  have base : Path 6311 2 14201 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (2103+55296*t)=6311+165888*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path2103_1 (t : Nat) :
    Path (X (538585+14155776*t)) 10 (14201+373248*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 1615757 10 14201 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (538585+14155776*t)=1615757+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path2103_2 (t : Nat) :
    Path (Y (538585+14155776*t)) 5 (12269657+322486272*t) 3 19 "OOOEE" := by
  have base : Path 14541815 5 12269657 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (538585+14155776*t)=14541815+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path2103_3 (t : Nat) :
    Path (X (2423635+63700992*t)) 4 (12269657+322486272*t) 3 23 "OOEO" := by
  have base : Path 7270907 4 12269657 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (2423635+63700992*t)=7270907+191102976*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path2103_4 (t : Nat) :
    Path (Y (2423635+63700992*t)) 7 (1533707+40310784*t) 1 1 "OEEEEEE" := by
  have base : Path 65438165 7 1533707 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (2423635+63700992*t)=65438165+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=13436928) base (by decide) (by decide) t

theorem path2103_5 (t : Nat) :
    Path (X (807877+21233664*t)) 7 (1533707+40310784*t) 4 223 "OEOEEOO" := by
  have base : Path 2423633 7 1533707 4 223 "OEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (807877+21233664*t)=2423633+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem path2103_6 (t : Nat) :
    Path (Y (807877+21233664*t)) 14 (323516+8503056*t) 5 287 "OOEOOOEEEEEEEE" := by
  have base : Path 21812699 14 323516 5 287 "OOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (807877+21233664*t)=21812699+573308928*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path2103_7 (t : Nat) :
    Path (X (454429+11943936*t)) 10 (323516+8503056*t) 5 1157 "OEOOEEEOEO" := by
  have base : Path 1363289 10 323516 5 1157 "OEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (454429+11943936*t)=1363289+35831808*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path2103_8 (t : Nat) :
    Path (Y (454429+11943936*t)) 9 (647030+17006112*t) 3 79 "OOEEEEOEE" := by
  have base : Path 12269603 9 647030 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (454429+11943936*t)=12269603+322486272*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path2103_9 (t : Nat) :
    Path (X (1211809+31850496*t)) 12 (647030+17006112*t) 6 7139 "OEEEOOEOEOEO" := by
  have base : Path 3635429 12 647030 6 7139 "OEEEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1211809+31850496*t)=3635429+95551488*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path2103_10 (t : Nat) :
    Path (Y (1211809+31850496*t)) 17 (1637792+43046721*t) 8 212881 "OOOOEEEEOEEEOEEOO" := by
  have base : Path 32718863 17 1637792 8 212881 "OOOOEEEEOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (1211809+31850496*t)=32718863+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path2103_11 (t : Nat) :
    Path (X (275754301+7247757312*t)) 28 (1637792+43046721*t) 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
  have base : Path 827262905 28 1637792 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (275754301+7247757312*t)=827262905+21743271936*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path2103_12 (t : Nat) :
    Path (Y (275754301+7247757312*t)) 28 (60659+1594323*t) 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
  have base : Path 7445366147 28 60659 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (275754301+7247757312*t)=7445366147+195689447424*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path2103_13 (t : Nat) :
    Path (Y (2103+55296*t)) 11 (60659+1594323*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 56801 11 60659 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (2103+55296*t)=56801+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem route2103 (t : Nat) : Route (2103+55296*t) 28 (X (2103+55296*t)) 6 := by
  refine Route.step (joinPaths (path2103_0 t) (path2103_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 2103 55296 t 538585 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=34) rfl)
  refine Route.step (joinPaths (path2103_2 t) (path2103_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 2103 55296 t 2423635 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=35) rfl)
  refine Route.step (joinPaths (path2103_4 t) (path2103_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 2103 55296 t 807877 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=36) rfl)
  refine Route.step (joinPaths (path2103_6 t) (path2103_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 2103 55296 t 454429 11943936
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=37) rfl)
  refine Route.step (joinPaths (path2103_8 t) (path2103_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 2103 55296 t 1211809 31850496
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=38) rfl)
  refine Route.step (joinPaths (path2103_10 t) (path2103_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 2103 55296 t 275754301 7247757312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=39) rfl)
  exact Route.finish (joinPaths (path2103_12 t) (path2103_13 t) (by decide) (by decide))

theorem path8247_0 (t : Nat) :
    Path (X (8247+55296*t)) 2 (55673+373248*t) 2 5 "OO" := by
  have base : Path 24743 2 55673 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (8247+55296*t)=24743+165888*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path8247_1 (t : Nat) :
    Path (X (2111449+14155776*t)) 10 (55673+373248*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 6334349 10 55673 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (2111449+14155776*t)=6334349+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path8247_2 (t : Nat) :
    Path (Y (2111449+14155776*t)) 5 (48101465+322486272*t) 3 19 "OOOEE" := by
  have base : Path 57009143 5 48101465 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (2111449+14155776*t)=57009143+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path8247_3 (t : Nat) :
    Path (X (9501523+63700992*t)) 4 (48101465+322486272*t) 3 23 "OOEO" := by
  have base : Path 28504571 4 48101465 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (9501523+63700992*t)=28504571+191102976*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path8247_4 (t : Nat) :
    Path (Y (9501523+63700992*t)) 7 (6012683+40310784*t) 1 1 "OEEEEEE" := by
  have base : Path 256541141 7 6012683 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (9501523+63700992*t)=256541141+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=13436928) base (by decide) (by decide) t

theorem path8247_5 (t : Nat) :
    Path (X (3167173+21233664*t)) 7 (6012683+40310784*t) 4 223 "OEOEEOO" := by
  have base : Path 9501521 7 6012683 4 223 "OEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (3167173+21233664*t)=9501521+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem path8247_6 (t : Nat) :
    Path (Y (3167173+21233664*t)) 14 (1268300+8503056*t) 5 287 "OOEOOOEEEEEEEE" := by
  have base : Path 85513691 14 1268300 5 287 "OOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (3167173+21233664*t)=85513691+573308928*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path8247_7 (t : Nat) :
    Path (X (1781533+11943936*t)) 10 (1268300+8503056*t) 5 1157 "OEOOEEEOEO" := by
  have base : Path 5344601 10 1268300 5 1157 "OEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (1781533+11943936*t)=5344601+35831808*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path8247_8 (t : Nat) :
    Path (Y (1781533+11943936*t)) 9 (2536598+17006112*t) 3 79 "OOEEEEOEE" := by
  have base : Path 48101411 9 2536598 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1781533+11943936*t)=48101411+322486272*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path8247_9 (t : Nat) :
    Path (X (4750753+31850496*t)) 12 (2536598+17006112*t) 6 7139 "OEEEOOEOEOEO" := by
  have base : Path 14252261 12 2536598 6 7139 "OEEEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (4750753+31850496*t)=14252261+95551488*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path8247_10 (t : Nat) :
    Path (Y (4750753+31850496*t)) 17 (6420761+43046721*t) 8 212881 "OOOOEEEEOEEEOEEOO" := by
  have base : Path 128270351 17 6420761 8 212881 "OOOOEEEEOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (4750753+31850496*t)=128270351+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path8247_11 (t : Nat) :
    Path (X (1081060669+7247757312*t)) 28 (6420761+43046721*t) 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
  have base : Path 3243182009 28 6420761 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (1081060669+7247757312*t)=3243182009+21743271936*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path8247_12 (t : Nat) :
    Path (Y (1081060669+7247757312*t)) 28 (237806+1594323*t) 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
  have base : Path 29188638083 28 237806 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (1081060669+7247757312*t)=29188638083+195689447424*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path8247_13 (t : Nat) :
    Path (Y (8247+55296*t)) 11 (237806+1594323*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 222689 11 237806 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (8247+55296*t)=222689+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem route8247 (t : Nat) : Route (8247+55296*t) 28 (X (8247+55296*t)) 6 := by
  refine Route.step (joinPaths (path8247_0 t) (path8247_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 8247 55296 t 2111449 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=40) rfl)
  refine Route.step (joinPaths (path8247_2 t) (path8247_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 8247 55296 t 9501523 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=41) rfl)
  refine Route.step (joinPaths (path8247_4 t) (path8247_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 8247 55296 t 3167173 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=42) rfl)
  refine Route.step (joinPaths (path8247_6 t) (path8247_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 8247 55296 t 1781533 11943936
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=43) rfl)
  refine Route.step (joinPaths (path8247_8 t) (path8247_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 8247 55296 t 4750753 31850496
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=44) rfl)
  refine Route.step (joinPaths (path8247_10 t) (path8247_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 8247 55296 t 1081060669 7247757312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=45) rfl)
  exact Route.finish (joinPaths (path8247_12 t) (path8247_13 t) (by decide) (by decide))

theorem path14391_0 (t : Nat) :
    Path (X (14391+55296*t)) 2 (97145+373248*t) 2 5 "OO" := by
  have base : Path 43175 2 97145 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (14391+55296*t)=43175+165888*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path14391_1 (t : Nat) :
    Path (X (3684313+14155776*t)) 10 (97145+373248*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 11052941 10 97145 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (3684313+14155776*t)=11052941+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path14391_2 (t : Nat) :
    Path (Y (3684313+14155776*t)) 5 (83933273+322486272*t) 3 19 "OOOEE" := by
  have base : Path 99476471 5 83933273 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (3684313+14155776*t)=99476471+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path14391_3 (t : Nat) :
    Path (X (16579411+63700992*t)) 4 (83933273+322486272*t) 3 23 "OOEO" := by
  have base : Path 49738235 4 83933273 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (16579411+63700992*t)=49738235+191102976*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path14391_4 (t : Nat) :
    Path (Y (16579411+63700992*t)) 7 (10491659+40310784*t) 1 1 "OEEEEEE" := by
  have base : Path 447644117 7 10491659 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (16579411+63700992*t)=447644117+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=13436928) base (by decide) (by decide) t

theorem path14391_5 (t : Nat) :
    Path (X (5526469+21233664*t)) 7 (10491659+40310784*t) 4 223 "OEOEEOO" := by
  have base : Path 16579409 7 10491659 4 223 "OEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (5526469+21233664*t)=16579409+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem path14391_6 (t : Nat) :
    Path (Y (5526469+21233664*t)) 14 (2213084+8503056*t) 5 287 "OOEOOOEEEEEEEE" := by
  have base : Path 149214683 14 2213084 5 287 "OOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (5526469+21233664*t)=149214683+573308928*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path14391_7 (t : Nat) :
    Path (X (3108637+11943936*t)) 10 (2213084+8503056*t) 5 1157 "OEOOEEEOEO" := by
  have base : Path 9325913 10 2213084 5 1157 "OEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (3108637+11943936*t)=9325913+35831808*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path14391_8 (t : Nat) :
    Path (Y (3108637+11943936*t)) 9 (4426166+17006112*t) 3 79 "OOEEEEOEE" := by
  have base : Path 83933219 9 4426166 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (3108637+11943936*t)=83933219+322486272*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path14391_9 (t : Nat) :
    Path (X (8289697+31850496*t)) 12 (4426166+17006112*t) 6 7139 "OEEEOOEOEOEO" := by
  have base : Path 24869093 12 4426166 6 7139 "OEEEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (8289697+31850496*t)=24869093+95551488*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path14391_10 (t : Nat) :
    Path (Y (8289697+31850496*t)) 17 (11203730+43046721*t) 8 212881 "OOOOEEEEOEEEOEEOO" := by
  have base : Path 223821839 17 11203730 8 212881 "OOOOEEEEOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (8289697+31850496*t)=223821839+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path14391_11 (t : Nat) :
    Path (X (1886367037+7247757312*t)) 28 (11203730+43046721*t) 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
  have base : Path 5659101113 28 11203730 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (1886367037+7247757312*t)=5659101113+21743271936*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path14391_12 (t : Nat) :
    Path (Y (1886367037+7247757312*t)) 28 (414953+1594323*t) 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
  have base : Path 50931910019 28 414953 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (1886367037+7247757312*t)=50931910019+195689447424*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path14391_13 (t : Nat) :
    Path (Y (14391+55296*t)) 11 (414953+1594323*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 388577 11 414953 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (14391+55296*t)=388577+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem route14391 (t : Nat) : Route (14391+55296*t) 28 (X (14391+55296*t)) 6 := by
  refine Route.step (joinPaths (path14391_0 t) (path14391_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 14391 55296 t 3684313 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=46) rfl)
  refine Route.step (joinPaths (path14391_2 t) (path14391_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 14391 55296 t 16579411 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=47) rfl)
  refine Route.step (joinPaths (path14391_4 t) (path14391_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 14391 55296 t 5526469 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=48) rfl)
  refine Route.step (joinPaths (path14391_6 t) (path14391_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 14391 55296 t 3108637 11943936
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=49) rfl)
  refine Route.step (joinPaths (path14391_8 t) (path14391_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 14391 55296 t 8289697 31850496
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=50) rfl)
  refine Route.step (joinPaths (path14391_10 t) (path14391_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 14391 55296 t 1886367037 7247757312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=51) rfl)
  exact Route.finish (joinPaths (path14391_12 t) (path14391_13 t) (by decide) (by decide))

theorem path20535_0 (t : Nat) :
    Path (X (20535+55296*t)) 2 (138617+373248*t) 2 5 "OO" := by
  have base : Path 61607 2 138617 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (20535+55296*t)=61607+165888*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path20535_1 (t : Nat) :
    Path (X (5257177+14155776*t)) 10 (138617+373248*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 15771533 10 138617 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (5257177+14155776*t)=15771533+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path20535_2 (t : Nat) :
    Path (Y (5257177+14155776*t)) 5 (119765081+322486272*t) 3 19 "OOOEE" := by
  have base : Path 141943799 5 119765081 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (5257177+14155776*t)=141943799+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path20535_3 (t : Nat) :
    Path (X (23657299+63700992*t)) 4 (119765081+322486272*t) 3 23 "OOEO" := by
  have base : Path 70971899 4 119765081 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (23657299+63700992*t)=70971899+191102976*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path20535_4 (t : Nat) :
    Path (Y (23657299+63700992*t)) 7 (14970635+40310784*t) 1 1 "OEEEEEE" := by
  have base : Path 638747093 7 14970635 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (23657299+63700992*t)=638747093+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=13436928) base (by decide) (by decide) t

theorem path20535_5 (t : Nat) :
    Path (X (7885765+21233664*t)) 7 (14970635+40310784*t) 4 223 "OEOEEOO" := by
  have base : Path 23657297 7 14970635 4 223 "OEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (7885765+21233664*t)=23657297+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem path20535_6 (t : Nat) :
    Path (Y (7885765+21233664*t)) 14 (3157868+8503056*t) 5 287 "OOEOOOEEEEEEEE" := by
  have base : Path 212915675 14 3157868 5 287 "OOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (7885765+21233664*t)=212915675+573308928*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path20535_7 (t : Nat) :
    Path (X (4435741+11943936*t)) 10 (3157868+8503056*t) 5 1157 "OEOOEEEOEO" := by
  have base : Path 13307225 10 3157868 5 1157 "OEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (4435741+11943936*t)=13307225+35831808*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path20535_8 (t : Nat) :
    Path (Y (4435741+11943936*t)) 9 (6315734+17006112*t) 3 79 "OOEEEEOEE" := by
  have base : Path 119765027 9 6315734 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (4435741+11943936*t)=119765027+322486272*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path20535_9 (t : Nat) :
    Path (X (11828641+31850496*t)) 12 (6315734+17006112*t) 6 7139 "OEEEOOEOEOEO" := by
  have base : Path 35485925 12 6315734 6 7139 "OEEEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (11828641+31850496*t)=35485925+95551488*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path20535_10 (t : Nat) :
    Path (Y (11828641+31850496*t)) 17 (15986699+43046721*t) 8 212881 "OOOOEEEEOEEEOEEOO" := by
  have base : Path 319373327 17 15986699 8 212881 "OOOOEEEEOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (11828641+31850496*t)=319373327+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path20535_11 (t : Nat) :
    Path (X (2691673405+7247757312*t)) 28 (15986699+43046721*t) 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
  have base : Path 8075020217 28 15986699 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (2691673405+7247757312*t)=8075020217+21743271936*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path20535_12 (t : Nat) :
    Path (Y (2691673405+7247757312*t)) 28 (592100+1594323*t) 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
  have base : Path 72675181955 28 592100 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (2691673405+7247757312*t)=72675181955+195689447424*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path20535_13 (t : Nat) :
    Path (Y (20535+55296*t)) 11 (592100+1594323*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 554465 11 592100 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (20535+55296*t)=554465+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem route20535 (t : Nat) : Route (20535+55296*t) 28 (X (20535+55296*t)) 6 := by
  refine Route.step (joinPaths (path20535_0 t) (path20535_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 20535 55296 t 5257177 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=52) rfl)
  refine Route.step (joinPaths (path20535_2 t) (path20535_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 20535 55296 t 23657299 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=53) rfl)
  refine Route.step (joinPaths (path20535_4 t) (path20535_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 20535 55296 t 7885765 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=54) rfl)
  refine Route.step (joinPaths (path20535_6 t) (path20535_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 20535 55296 t 4435741 11943936
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=55) rfl)
  refine Route.step (joinPaths (path20535_8 t) (path20535_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 20535 55296 t 11828641 31850496
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=56) rfl)
  refine Route.step (joinPaths (path20535_10 t) (path20535_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 20535 55296 t 2691673405 7247757312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=57) rfl)
  exact Route.finish (joinPaths (path20535_12 t) (path20535_13 t) (by decide) (by decide))

theorem path26679_0 (t : Nat) :
    Path (X (26679+55296*t)) 2 (180089+373248*t) 2 5 "OO" := by
  have base : Path 80039 2 180089 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (26679+55296*t)=80039+165888*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path26679_1 (t : Nat) :
    Path (X (6830041+14155776*t)) 10 (180089+373248*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 20490125 10 180089 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (6830041+14155776*t)=20490125+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path26679_2 (t : Nat) :
    Path (Y (6830041+14155776*t)) 5 (155596889+322486272*t) 3 19 "OOOEE" := by
  have base : Path 184411127 5 155596889 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (6830041+14155776*t)=184411127+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path26679_3 (t : Nat) :
    Path (X (30735187+63700992*t)) 4 (155596889+322486272*t) 3 23 "OOEO" := by
  have base : Path 92205563 4 155596889 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (30735187+63700992*t)=92205563+191102976*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path26679_4 (t : Nat) :
    Path (Y (30735187+63700992*t)) 7 (19449611+40310784*t) 1 1 "OEEEEEE" := by
  have base : Path 829850069 7 19449611 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (30735187+63700992*t)=829850069+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=13436928) base (by decide) (by decide) t

theorem path26679_5 (t : Nat) :
    Path (X (10245061+21233664*t)) 7 (19449611+40310784*t) 4 223 "OEOEEOO" := by
  have base : Path 30735185 7 19449611 4 223 "OEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (10245061+21233664*t)=30735185+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem path26679_6 (t : Nat) :
    Path (Y (10245061+21233664*t)) 14 (4102652+8503056*t) 5 287 "OOEOOOEEEEEEEE" := by
  have base : Path 276616667 14 4102652 5 287 "OOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (10245061+21233664*t)=276616667+573308928*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path26679_7 (t : Nat) :
    Path (X (5762845+11943936*t)) 10 (4102652+8503056*t) 5 1157 "OEOOEEEOEO" := by
  have base : Path 17288537 10 4102652 5 1157 "OEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (5762845+11943936*t)=17288537+35831808*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path26679_8 (t : Nat) :
    Path (Y (5762845+11943936*t)) 9 (8205302+17006112*t) 3 79 "OOEEEEOEE" := by
  have base : Path 155596835 9 8205302 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (5762845+11943936*t)=155596835+322486272*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path26679_9 (t : Nat) :
    Path (X (15367585+31850496*t)) 12 (8205302+17006112*t) 6 7139 "OEEEOOEOEOEO" := by
  have base : Path 46102757 12 8205302 6 7139 "OEEEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (15367585+31850496*t)=46102757+95551488*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path26679_10 (t : Nat) :
    Path (Y (15367585+31850496*t)) 17 (20769668+43046721*t) 8 212881 "OOOOEEEEOEEEOEEOO" := by
  have base : Path 414924815 17 20769668 8 212881 "OOOOEEEEOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (15367585+31850496*t)=414924815+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path26679_11 (t : Nat) :
    Path (X (3496979773+7247757312*t)) 28 (20769668+43046721*t) 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
  have base : Path 10490939321 28 20769668 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (3496979773+7247757312*t)=10490939321+21743271936*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path26679_12 (t : Nat) :
    Path (Y (3496979773+7247757312*t)) 28 (769247+1594323*t) 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
  have base : Path 94418453891 28 769247 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (3496979773+7247757312*t)=94418453891+195689447424*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path26679_13 (t : Nat) :
    Path (Y (26679+55296*t)) 11 (769247+1594323*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 720353 11 769247 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (26679+55296*t)=720353+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem route26679 (t : Nat) : Route (26679+55296*t) 28 (X (26679+55296*t)) 6 := by
  refine Route.step (joinPaths (path26679_0 t) (path26679_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 26679 55296 t 6830041 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=58) rfl)
  refine Route.step (joinPaths (path26679_2 t) (path26679_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 26679 55296 t 30735187 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=59) rfl)
  refine Route.step (joinPaths (path26679_4 t) (path26679_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 26679 55296 t 10245061 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=60) rfl)
  refine Route.step (joinPaths (path26679_6 t) (path26679_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 26679 55296 t 5762845 11943936
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=61) rfl)
  refine Route.step (joinPaths (path26679_8 t) (path26679_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 26679 55296 t 15367585 31850496
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=62) rfl)
  refine Route.step (joinPaths (path26679_10 t) (path26679_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 26679 55296 t 3496979773 7247757312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=63) rfl)
  exact Route.finish (joinPaths (path26679_12 t) (path26679_13 t) (by decide) (by decide))

theorem path32823_0 (t : Nat) :
    Path (X (32823+55296*t)) 2 (221561+373248*t) 2 5 "OO" := by
  have base : Path 98471 2 221561 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (32823+55296*t)=98471+165888*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path32823_1 (t : Nat) :
    Path (X (8402905+14155776*t)) 10 (221561+373248*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 25208717 10 221561 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (8402905+14155776*t)=25208717+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path32823_2 (t : Nat) :
    Path (Y (8402905+14155776*t)) 5 (191428697+322486272*t) 3 19 "OOOEE" := by
  have base : Path 226878455 5 191428697 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (8402905+14155776*t)=226878455+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path32823_3 (t : Nat) :
    Path (X (37813075+63700992*t)) 4 (191428697+322486272*t) 3 23 "OOEO" := by
  have base : Path 113439227 4 191428697 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (37813075+63700992*t)=113439227+191102976*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path32823_4 (t : Nat) :
    Path (Y (37813075+63700992*t)) 7 (23928587+40310784*t) 1 1 "OEEEEEE" := by
  have base : Path 1020953045 7 23928587 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (37813075+63700992*t)=1020953045+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=13436928) base (by decide) (by decide) t

theorem path32823_5 (t : Nat) :
    Path (X (12604357+21233664*t)) 7 (23928587+40310784*t) 4 223 "OEOEEOO" := by
  have base : Path 37813073 7 23928587 4 223 "OEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (12604357+21233664*t)=37813073+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem path32823_6 (t : Nat) :
    Path (Y (12604357+21233664*t)) 14 (5047436+8503056*t) 5 287 "OOEOOOEEEEEEEE" := by
  have base : Path 340317659 14 5047436 5 287 "OOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (12604357+21233664*t)=340317659+573308928*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path32823_7 (t : Nat) :
    Path (X (7089949+11943936*t)) 10 (5047436+8503056*t) 5 1157 "OEOOEEEOEO" := by
  have base : Path 21269849 10 5047436 5 1157 "OEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (7089949+11943936*t)=21269849+35831808*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path32823_8 (t : Nat) :
    Path (Y (7089949+11943936*t)) 9 (10094870+17006112*t) 3 79 "OOEEEEOEE" := by
  have base : Path 191428643 9 10094870 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (7089949+11943936*t)=191428643+322486272*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path32823_9 (t : Nat) :
    Path (X (18906529+31850496*t)) 12 (10094870+17006112*t) 6 7139 "OEEEOOEOEOEO" := by
  have base : Path 56719589 12 10094870 6 7139 "OEEEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (18906529+31850496*t)=56719589+95551488*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path32823_10 (t : Nat) :
    Path (Y (18906529+31850496*t)) 17 (25552637+43046721*t) 8 212881 "OOOOEEEEOEEEOEEOO" := by
  have base : Path 510476303 17 25552637 8 212881 "OOOOEEEEOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (18906529+31850496*t)=510476303+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path32823_11 (t : Nat) :
    Path (X (4302286141+7247757312*t)) 28 (25552637+43046721*t) 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
  have base : Path 12906858425 28 25552637 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (4302286141+7247757312*t)=12906858425+21743271936*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path32823_12 (t : Nat) :
    Path (Y (4302286141+7247757312*t)) 28 (946394+1594323*t) 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
  have base : Path 116161725827 28 946394 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4302286141+7247757312*t)=116161725827+195689447424*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path32823_13 (t : Nat) :
    Path (Y (32823+55296*t)) 11 (946394+1594323*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 886241 11 946394 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (32823+55296*t)=886241+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem route32823 (t : Nat) : Route (32823+55296*t) 28 (X (32823+55296*t)) 6 := by
  refine Route.step (joinPaths (path32823_0 t) (path32823_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 32823 55296 t 8402905 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=64) rfl)
  refine Route.step (joinPaths (path32823_2 t) (path32823_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 32823 55296 t 37813075 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=65) rfl)
  refine Route.step (joinPaths (path32823_4 t) (path32823_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 32823 55296 t 12604357 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=66) rfl)
  refine Route.step (joinPaths (path32823_6 t) (path32823_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 32823 55296 t 7089949 11943936
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=67) rfl)
  refine Route.step (joinPaths (path32823_8 t) (path32823_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 32823 55296 t 18906529 31850496
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=68) rfl)
  refine Route.step (joinPaths (path32823_10 t) (path32823_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 32823 55296 t 4302286141 7247757312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=69) rfl)
  exact Route.finish (joinPaths (path32823_12 t) (path32823_13 t) (by decide) (by decide))

theorem path38967_0 (t : Nat) :
    Path (X (38967+55296*t)) 2 (263033+373248*t) 2 5 "OO" := by
  have base : Path 116903 2 263033 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (38967+55296*t)=116903+165888*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path38967_1 (t : Nat) :
    Path (X (9975769+14155776*t)) 10 (263033+373248*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 29927309 10 263033 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (9975769+14155776*t)=29927309+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path38967_2 (t : Nat) :
    Path (Y (9975769+14155776*t)) 5 (227260505+322486272*t) 3 19 "OOOEE" := by
  have base : Path 269345783 5 227260505 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (9975769+14155776*t)=269345783+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path38967_3 (t : Nat) :
    Path (X (44890963+63700992*t)) 4 (227260505+322486272*t) 3 23 "OOEO" := by
  have base : Path 134672891 4 227260505 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (44890963+63700992*t)=134672891+191102976*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path38967_4 (t : Nat) :
    Path (Y (44890963+63700992*t)) 7 (28407563+40310784*t) 1 1 "OEEEEEE" := by
  have base : Path 1212056021 7 28407563 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (44890963+63700992*t)=1212056021+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=13436928) base (by decide) (by decide) t

theorem path38967_5 (t : Nat) :
    Path (X (14963653+21233664*t)) 7 (28407563+40310784*t) 4 223 "OEOEEOO" := by
  have base : Path 44890961 7 28407563 4 223 "OEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (14963653+21233664*t)=44890961+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem path38967_6 (t : Nat) :
    Path (Y (14963653+21233664*t)) 14 (5992220+8503056*t) 5 287 "OOEOOOEEEEEEEE" := by
  have base : Path 404018651 14 5992220 5 287 "OOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (14963653+21233664*t)=404018651+573308928*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path38967_7 (t : Nat) :
    Path (X (8417053+11943936*t)) 10 (5992220+8503056*t) 5 1157 "OEOOEEEOEO" := by
  have base : Path 25251161 10 5992220 5 1157 "OEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (8417053+11943936*t)=25251161+35831808*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path38967_8 (t : Nat) :
    Path (Y (8417053+11943936*t)) 9 (11984438+17006112*t) 3 79 "OOEEEEOEE" := by
  have base : Path 227260451 9 11984438 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (8417053+11943936*t)=227260451+322486272*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path38967_9 (t : Nat) :
    Path (X (22445473+31850496*t)) 12 (11984438+17006112*t) 6 7139 "OEEEOOEOEOEO" := by
  have base : Path 67336421 12 11984438 6 7139 "OEEEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (22445473+31850496*t)=67336421+95551488*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path38967_10 (t : Nat) :
    Path (Y (22445473+31850496*t)) 17 (30335606+43046721*t) 8 212881 "OOOOEEEEOEEEOEEOO" := by
  have base : Path 606027791 17 30335606 8 212881 "OOOOEEEEOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (22445473+31850496*t)=606027791+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path38967_11 (t : Nat) :
    Path (X (5107592509+7247757312*t)) 28 (30335606+43046721*t) 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
  have base : Path 15322777529 28 30335606 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (5107592509+7247757312*t)=15322777529+21743271936*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path38967_12 (t : Nat) :
    Path (Y (5107592509+7247757312*t)) 28 (1123541+1594323*t) 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
  have base : Path 137904997763 28 1123541 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (5107592509+7247757312*t)=137904997763+195689447424*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path38967_13 (t : Nat) :
    Path (Y (38967+55296*t)) 11 (1123541+1594323*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 1052129 11 1123541 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (38967+55296*t)=1052129+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem route38967 (t : Nat) : Route (38967+55296*t) 28 (X (38967+55296*t)) 6 := by
  refine Route.step (joinPaths (path38967_0 t) (path38967_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 38967 55296 t 9975769 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=70) rfl)
  refine Route.step (joinPaths (path38967_2 t) (path38967_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 38967 55296 t 44890963 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=71) rfl)
  refine Route.step (joinPaths (path38967_4 t) (path38967_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 38967 55296 t 14963653 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=72) rfl)
  refine Route.step (joinPaths (path38967_6 t) (path38967_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 38967 55296 t 8417053 11943936
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=73) rfl)
  refine Route.step (joinPaths (path38967_8 t) (path38967_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 38967 55296 t 22445473 31850496
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=74) rfl)
  refine Route.step (joinPaths (path38967_10 t) (path38967_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 38967 55296 t 5107592509 7247757312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=75) rfl)
  exact Route.finish (joinPaths (path38967_12 t) (path38967_13 t) (by decide) (by decide))

theorem path51255_0 (t : Nat) :
    Path (X (51255+55296*t)) 2 (345977+373248*t) 2 5 "OO" := by
  have base : Path 153767 2 345977 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (51255+55296*t)=153767+165888*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path51255_1 (t : Nat) :
    Path (X (13121497+14155776*t)) 10 (345977+373248*t) 2 11 "OEEOEEEEEE" := by
  have base : Path 39364493 10 345977 2 11 "OEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (13121497+14155776*t)=39364493+42467328*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path51255_2 (t : Nat) :
    Path (Y (13121497+14155776*t)) 5 (298924121+322486272*t) 3 19 "OOOEE" := by
  have base : Path 354280439 5 298924121 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (13121497+14155776*t)=354280439+382205952*t by unfold Y; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path51255_3 (t : Nat) :
    Path (X (59046739+63700992*t)) 4 (298924121+322486272*t) 3 23 "OOEO" := by
  have base : Path 177140219 4 298924121 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (59046739+63700992*t)=177140219+191102976*t by unfold X; omega]
  exact liftAffine (z:=11943936) base (by decide) (by decide) t

theorem path51255_4 (t : Nat) :
    Path (Y (59046739+63700992*t)) 7 (37365515+40310784*t) 1 1 "OEEEEEE" := by
  have base : Path 1594261973 7 37365515 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (59046739+63700992*t)=1594261973+1719926784*t by unfold Y; omega]
  exact liftAffine (z:=13436928) base (by decide) (by decide) t

theorem path51255_5 (t : Nat) :
    Path (X (19682245+21233664*t)) 7 (37365515+40310784*t) 4 223 "OEOEEOO" := by
  have base : Path 59046737 7 37365515 4 223 "OEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (19682245+21233664*t)=59046737+63700992*t by unfold X; omega]
  exact liftAffine (z:=497664) base (by decide) (by decide) t

theorem path51255_6 (t : Nat) :
    Path (Y (19682245+21233664*t)) 14 (7881788+8503056*t) 5 287 "OOEOOOEEEEEEEE" := by
  have base : Path 531420635 14 7881788 5 287 "OOEOOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (19682245+21233664*t)=531420635+573308928*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path51255_7 (t : Nat) :
    Path (X (11071261+11943936*t)) 10 (7881788+8503056*t) 5 1157 "OEOOEEEOEO" := by
  have base : Path 33213785 10 7881788 5 1157 "OEOOEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (11071261+11943936*t)=33213785+35831808*t by unfold X; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path51255_8 (t : Nat) :
    Path (Y (11071261+11943936*t)) 9 (15763574+17006112*t) 3 79 "OOEEEEOEE" := by
  have base : Path 298924067 9 15763574 3 79 "OOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (11071261+11943936*t)=298924067+322486272*t by unfold Y; omega]
  exact liftAffine (z:=629856) base (by decide) (by decide) t

theorem path51255_9 (t : Nat) :
    Path (X (29523361+31850496*t)) 12 (15763574+17006112*t) 6 7139 "OEEEOOEOEOEO" := by
  have base : Path 88570085 12 15763574 6 7139 "OEEEOOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (29523361+31850496*t)=88570085+95551488*t by unfold X; omega]
  exact liftAffine (z:=23328) base (by decide) (by decide) t

theorem path51255_10 (t : Nat) :
    Path (Y (29523361+31850496*t)) 17 (39901544+43046721*t) 8 212881 "OOOOEEEEOEEEOEEOO" := by
  have base : Path 797130767 17 39901544 8 212881 "OOOOEEEEOEEEOEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (29523361+31850496*t)=797130767+859963392*t by unfold Y; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) t

theorem path51255_11 (t : Nat) :
    Path (X (6718205245+7247757312*t)) 28 (39901544+43046721*t) 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
  have base : Path 20154615737 28 39901544 12 16857047 "OEOOEOEEEOEOOEOEEOOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (6718205245+7247757312*t)=20154615737+21743271936*t by unfold X; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path51255_12 (t : Nat) :
    Path (Y (6718205245+7247757312*t)) 28 (1477835+1594323*t) 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
  have base : Path 181391541635 28 1477835 7 10562015 "OOEEEOEEOEEEEEEEOEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (6718205245+7247757312*t)=181391541635+195689447424*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem path51255_13 (t : Nat) :
    Path (Y (51255+55296*t)) 11 (1477835+1594323*t) 7 5845 "OEOEOOOOEEO" := by
  have base : Path 1383905 11 1477835 7 5845 "OEOEOOOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (51255+55296*t)=1383905+1492992*t by unfold Y; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem route51255 (t : Nat) : Route (51255+55296*t) 28 (X (51255+55296*t)) 6 := by
  refine Route.step (joinPaths (path51255_0 t) (path51255_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 51255 55296 t 13121497 14155776
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=76) rfl)
  refine Route.step (joinPaths (path51255_2 t) (path51255_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 51255 55296 t 59046739 63700992
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=77) rfl)
  refine Route.step (joinPaths (path51255_4 t) (path51255_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 51255 55296 t 19682245 21233664
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=78) rfl)
  refine Route.step (joinPaths (path51255_6 t) (path51255_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 51255 55296 t 11071261 11943936
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=79) rfl)
  refine Route.step (joinPaths (path51255_8 t) (path51255_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 51255 55296 t 29523361 31850496
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=80) rfl)
  refine Route.step (joinPaths (path51255_10 t) (path51255_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 51255 55296 t 6718205245 7247757312
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=81) rfl)
  exact Route.finish (joinPaths (path51255_12 t) (path51255_13 t) (by decide) (by decide))

theorem path57_0 (t : Nat) :
    Path (X (57+6144*t)) 8 (56+5832*t) 4 323 "OEEOEOEO" := by
  have base : Path 173 8 56 4 323 "OEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (57+6144*t)=173+18432*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem path57_1 (t : Nat) :
    Path (X (529+55296*t)) 8 (56+5832*t) 2 35 "OEEEEOEE" := by
  have base : Path 1589 8 56 2 35 "OEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (529+55296*t)=1589+165888*t by unfold X; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path57_2 (t : Nat) :
    Path (Y (529+55296*t)) 7 (27155+2834352*t) 5 211 "OOOOOEE" := by
  have base : Path 14303 7 27155 5 211 "OOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (529+55296*t)=14303+1492992*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem path57_3 (t : Nat) :
    Path (X (30133+3145728*t)) 16 (27155+2834352*t) 9 267197 "OEOEOOEEEEOOOOEO" := by
  have base : Path 90401 16 27155 9 267197 "OEOEOOEEEEOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (30133+3145728*t)=90401+9437184*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem path57_4 (t : Nat) :
    Path (Y (30133+3145728*t)) 18 (6788+708588*t) 7 66215 "OOEOEOEEEEEOOEEOEE" := by
  have base : Path 813611 18 6788 7 66215 "OOEOEOEEEEEOOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (30133+3145728*t)=813611+84934656*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path57_5 (t : Nat) :
    Path (X (6355+663552*t)) 11 (6788+708588*t) 6 1981 "OOEOOEOEEEO" := by
  have base : Path 19067 11 6788 6 1981 "OOEOOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (6355+663552*t)=19067+1990656*t by unfold X; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path57_6 (t : Nat) :
    Path (Y (6355+663552*t)) 7 (4022+419904*t) 1 1 "OEEEEEE" := by
  have base : Path 171605 7 4022 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (6355+663552*t)=171605+17915904*t by unfold Y; omega]
  exact liftAffine (z:=139968) base (by decide) (by decide) t

theorem path57_7 (t : Nat) :
    Path (X (595+62208*t)) 2 (4022+419904*t) 2 5 "OO" := by
  have base : Path 1787 2 4022 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (595+62208*t)=1787+186624*t by unfold X; omega]
  exact liftAffine (z:=46656) base (by decide) (by decide) t

theorem path57_8 (t : Nat) :
    Path (Y (595+62208*t)) 7 (377+39366*t) 1 1 "OEEEEEE" := by
  have base : Path 16085 7 377 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (595+62208*t)=16085+1679616*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem path57_9 (t : Nat) :
    Path (X (87+9216*t)) 9 (377+39366*t) 6 1297 "OOOEOEEOO" := by
  have base : Path 263 9 377 6 1297 "OOOEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (87+9216*t)=263+27648*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem path57_10 (t : Nat) :
    Path (Y (87+9216*t)) 9 (125+13122*t) 3 37 "OEOEOEEEE" := by
  have base : Path 2369 9 125 3 37 "OEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (87+9216*t)=2369+248832*t by unfold Y; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem path57_11 (t : Nat) :
    Path (X (14809+1572864*t)) 18 (125+13122*t) 6 379259 "OEEOEEEEEOEEOEEEOO" := by
  have base : Path 44429 18 125 6 379259 "OEEOEEEEEOEEOEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (14809+1572864*t)=44429+4718592*t by unfold X; omega]
  exact liftAffine (z:=18) base (by decide) (by decide) t

theorem path57_12 (t : Nat) :
    Path (Y (14809+1572864*t)) 5 (337385+35831808*t) 3 19 "OOOEE" := by
  have base : Path 399863 5 337385 3 19 "OOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (14809+1572864*t)=399863+42467328*t by unfold Y; omega]
  exact liftAffine (z:=1327104) base (by decide) (by decide) t

theorem path57_13 (t : Nat) :
    Path (X (66643+7077888*t)) 4 (337385+35831808*t) 3 23 "OOEO" := by
  have base : Path 199931 4 337385 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (66643+7077888*t)=199931+21233664*t by unfold X; omega]
  exact liftAffine (z:=1327104) base (by decide) (by decide) t

theorem path57_14 (t : Nat) :
    Path (Y (66643+7077888*t)) 7 (42173+4478976*t) 1 1 "OEEEEEE" := by
  have base : Path 1799381 7 42173 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (66643+7077888*t)=1799381+191102976*t by unfold Y; omega]
  exact liftAffine (z:=1492992) base (by decide) (by decide) t

theorem path57_15 (t : Nat) :
    Path (X (947809+100663296*t)) 14 (42173+4478976*t) 5 9185 "OEEEOOOEEEEEEO" := by
  have base : Path 2843429 14 42173 5 9185 "OEEEOOOEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (947809+100663296*t)=2843429+301989888*t by unfold X; omega]
  exact liftAffine (z:=18432) base (by decide) (by decide) t

theorem path57_16 (t : Nat) :
    Path (Y (947809+100663296*t)) 22 (4448+472392*t) 6 525065 "OOOOEEOEEEEEEEEEEEEOEE" := by
  have base : Path 25590863 22 4448 6 525065 "OOOOEEOEEEEEEEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (947809+100663296*t)=25590863+2717908992*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path57_17 (t : Nat) :
    Path (X (3513+373248*t)) 6 (4448+472392*t) 3 65 "OEEOEO" := by
  have base : Path 10541 6 4448 3 65 "OEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (3513+373248*t)=10541+1119744*t by unfold X; omega]
  exact liftAffine (z:=17496) base (by decide) (by decide) t

theorem path57_18 (t : Nat) :
    Path (Y (3513+373248*t)) 9 (5003+531441*t) 3 19 "OOOEEEEEE" := by
  have base : Path 94871 9 5003 3 19 "OOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (3513+373248*t)=94871+10077696*t by unfold Y; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) t

theorem path57_19 (t : Nat) :
    Path (X (14803+1572864*t)) 19 (5003+531441*t) 10 587725 "OOEOOEOEOEEOEOEOEEO" := by
  have base : Path 44411 19 5003 10 587725 "OOEOOEOEOEEOEOEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (14803+1572864*t)=44411+4718592*t by unfold X; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) t

theorem path57_20 (t : Nat) :
    Path (Y (14803+1572864*t)) 18 (371+39366*t) 5 128081 "OEEEEEEEEEOOEEOOEE" := by
  have base : Path 399701 18 371 5 128081 "OEEEEEEEEEOOEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (14803+1572864*t)=399701+42467328*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem path57_21 (t : Nat) :
    Path (Y (57+6144*t)) 10 (371+39366*t) 5 1067 "OOOEEEEOEO" := by
  have base : Path 1559 10 371 5 1067 "OOOEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (57+6144*t)=1559+165888*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem route57 (t : Nat) : Route (57+6144*t) 22 (X (57+6144*t)) 10 := by
  refine Route.step (joinPaths (path57_0 t) (path57_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 529 55296
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=82) rfl)
  refine Route.step (joinPaths (path57_2 t) (path57_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 30133 3145728
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=83) rfl)
  refine Route.step (joinPaths (path57_4 t) (path57_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 6355 663552
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=84) rfl)
  refine Route.step (joinPaths (path57_6 t) (path57_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 595 62208
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=85) rfl)
  refine Route.step (joinPaths (path57_8 t) (path57_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 87 9216
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=86) rfl)
  refine Route.step (joinPaths (path57_10 t) (path57_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 14809 1572864
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=87) rfl)
  refine Route.step (joinPaths (path57_12 t) (path57_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 66643 7077888
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=88) rfl)
  refine Route.step (joinPaths (path57_14 t) (path57_15 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 947809 100663296
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=89) rfl)
  refine Route.step (joinPaths (path57_16 t) (path57_17 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 3513 373248
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=90) rfl)
  refine Route.step (joinPaths (path57_18 t) (path57_19 t) (by decide) (by decide)) ?_ ?_
  · exact source 57 6144 t 14803 1572864
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=91) rfl)
  exact Route.finish (joinPaths (path57_20 t) (path57_21 t) (by decide) (by decide))

theorem path4153_0 (t : Nat) :
    Path (X (4153+6144*t)) 8 (3944+5832*t) 4 323 "OEEOEOEO" := by
  have base : Path 12461 8 3944 4 323 "OEEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (4153+6144*t)=12461+18432*t by unfold X; omega]
  exact liftAffine (z:=72) base (by decide) (by decide) t

theorem path4153_1 (t : Nat) :
    Path (X (37393+55296*t)) 8 (3944+5832*t) 2 35 "OEEEEOEE" := by
  have base : Path 112181 8 3944 2 35 "OEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (37393+55296*t)=112181+165888*t by unfold X; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem path4153_2 (t : Nat) :
    Path (Y (37393+55296*t)) 7 (1916723+2834352*t) 5 211 "OOOOOEE" := by
  have base : Path 1009631 7 1916723 5 211 "OOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (37393+55296*t)=1009631+1492992*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem path4153_3 (t : Nat) :
    Path (X (4254571+6291456*t)) 17 (1916723+2834352*t) 9 514711 "OOEEEOOEEEEOOOOEO" := by
  have base : Path 12763715 17 1916723 9 514711 "OOEEEOOEEEEOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (4254571+6291456*t)=12763715+18874368*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem path4153_4 (t : Nat) :
    Path (Y (4254571+6291456*t)) 19 (479180+708588*t) 7 117121 "OEEOOEEEEOOEEOEEOEE" := by
  have base : Path 114873437 19 479180 7 117121 "OEEOOEEEEOOEEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (4254571+6291456*t)=114873437+169869312*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path4153_5 (t : Nat) :
    Path (X (448723+663552*t)) 11 (479180+708588*t) 6 1981 "OOEOOEOEEEO" := by
  have base : Path 1346171 11 479180 6 1981 "OOEOOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (448723+663552*t)=1346171+1990656*t by unfold X; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path4153_6 (t : Nat) :
    Path (Y (448723+663552*t)) 7 (283958+419904*t) 1 1 "OEEEEEE" := by
  have base : Path 12115541 7 283958 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (448723+663552*t)=12115541+17915904*t by unfold Y; omega]
  exact liftAffine (z:=139968) base (by decide) (by decide) t

theorem path4153_7 (t : Nat) :
    Path (X (42067+62208*t)) 2 (283958+419904*t) 2 5 "OO" := by
  have base : Path 126203 2 283958 2 5 "OO" := by
    unfold Path; decide +kernel
  rw [show X (42067+62208*t)=126203+186624*t by unfold X; omega]
  exact liftAffine (z:=46656) base (by decide) (by decide) t

theorem path4153_8 (t : Nat) :
    Path (Y (42067+62208*t)) 7 (26621+39366*t) 1 1 "OEEEEEE" := by
  have base : Path 1135829 7 26621 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (42067+62208*t)=1135829+1679616*t by unfold Y; omega]
  exact liftAffine (z:=13122) base (by decide) (by decide) t

theorem path4153_9 (t : Nat) :
    Path (X (6231+9216*t)) 9 (26621+39366*t) 6 1297 "OOOEOEEOO" := by
  have base : Path 18695 9 26621 6 1297 "OOOEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (6231+9216*t)=18695+27648*t by unfold X; omega]
  exact liftAffine (z:=54) base (by decide) (by decide) t

theorem path4153_10 (t : Nat) :
    Path (Y (6231+9216*t)) 9 (8873+13122*t) 3 37 "OEOEOEEEE" := by
  have base : Path 168257 9 8873 3 37 "OEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (6231+9216*t)=168257+248832*t by unfold Y; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem path4153_11 (t : Nat) :
    Path (X (7009+10368*t)) 6 (8873+13122*t) 3 89 "OEEEOO" := by
  have base : Path 21029 6 8873 3 89 "OEEEOO" := by
    unfold Path; decide +kernel
  rw [show X (7009+10368*t)=21029+31104*t by unfold X; omega]
  exact liftAffine (z:=486) base (by decide) (by decide) t

theorem path4153_12 (t : Nat) :
    Path (Y (7009+10368*t)) 0 (189263+279936*t) 0 0 "" := by
  have base : Path 189263 0 189263 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (7009+10368*t)=189263+279936*t by unfold Y; omega]
  exact liftAffine (z:=279936) base (by decide) (by decide) t

theorem path4153_13 (t : Nat) :
    Path (X (265849+393216*t)) 10 (189263+279936*t) 5 905 "OEEOEOOOEE" := by
  have base : Path 797549 10 189263 5 905 "OEEOEOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (265849+393216*t)=797549+1179648*t by unfold X; omega]
  exact liftAffine (z:=1152) base (by decide) (by decide) t

theorem path4153_14 (t : Nat) :
    Path (Y (265849+393216*t)) 16 (26615+39366*t) 5 491 "OOOEEEOOEEEEEEEE" := by
  have base : Path 7177943 16 26615 5 491 "OOOEEEOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (265849+393216*t)=7177943+10616832*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem path4153_15 (t : Nat) :
    Path (Y (4153+6144*t)) 10 (26615+39366*t) 5 1067 "OOOEEEEOEO" := by
  have base : Path 112151 10 26615 5 1067 "OOOEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (4153+6144*t)=112151+165888*t by unfold Y; omega]
  exact liftAffine (z:=162) base (by decide) (by decide) t

theorem route4153 (t : Nat) : Route (4153+6144*t) 19 (X (4153+6144*t)) 7 := by
  refine Route.step (joinPaths (path4153_0 t) (path4153_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 4153 6144 t 37393 55296
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=92) rfl)
  refine Route.step (joinPaths (path4153_2 t) (path4153_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 4153 6144 t 4254571 6291456
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=93) rfl)
  refine Route.step (joinPaths (path4153_4 t) (path4153_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 4153 6144 t 448723 663552
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=94) rfl)
  refine Route.step (joinPaths (path4153_6 t) (path4153_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 4153 6144 t 42067 62208
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=95) rfl)
  refine Route.step (joinPaths (path4153_8 t) (path4153_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 4153 6144 t 6231 9216
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=96) rfl)
  refine Route.step (joinPaths (path4153_10 t) (path4153_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 4153 6144 t 7009 10368
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=97) rfl)
  refine Route.step (joinPaths (path4153_12 t) (path4153_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 4153 6144 t 265849 393216
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=98) rfl)
  exact Route.finish (joinPaths (path4153_14 t) (path4153_15 t) (by decide) (by decide))

theorem path69_0 (t : Nat) :
    Path (X (69+6144*t)) 3 (236+20736*t) 2 7 "OEO" := by
  have base : Path 209 3 236 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (69+6144*t)=209+18432*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path69_1 (t : Nat) :
    Path (X (139+12288*t)) 4 (236+20736*t) 2 5 "OOEE" := by
  have base : Path 419 4 236 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (139+12288*t)=419+36864*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path69_2 (t : Nat) :
    Path (Y (139+12288*t)) 0 (3773+331776*t) 0 0 "" := by
  have base : Path 3773 0 3773 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (139+12288*t)=3773+331776*t by unfold Y; omega]
  exact liftAffine (z:=331776) base (by decide) (by decide) t

theorem path69_3 (t : Nat) :
    Path (X (1117+98304*t)) 3 (3773+331776*t) 2 7 "OEO" := by
  have base : Path 3353 3 3773 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (1117+98304*t)=3353+294912*t by unfold X; omega]
  exact liftAffine (z:=36864) base (by decide) (by decide) t

theorem path69_4 (t : Nat) :
    Path (Y (1117+98304*t)) 11 (398+34992*t) 3 271 "OOEEEEEEOEE" := by
  have base : Path 30179 11 398 3 271 "OOEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (1117+98304*t)=30179+2654208*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem path69_5 (t : Nat) :
    Path (X (3349+294912*t)) 11 (398+34992*t) 4 1135 "OEOEOEEEEEO" := by
  have base : Path 10049 11 398 4 1135 "OEOEOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (3349+294912*t)=10049+884736*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem path69_6 (t : Nat) :
    Path (Y (3349+294912*t)) 12 (5366+472392*t) 5 1487 "OOEOEEEEOOEE" := by
  have base : Path 90443 12 5366 5 1487 "OOEOEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (3349+294912*t)=90443+7962624*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem path69_7 (t : Nat) :
    Path (Y (69+6144*t)) 8 (5366+472392*t) 6 989 "OOEOOOEO" := by
  have base : Path 1883 8 5366 6 989 "OOEOOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (69+6144*t)=1883+165888*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem route69 (t : Nat) : Route (69+6144*t) 12 (X (69+6144*t)) 3 := by
  refine Route.step (joinPaths (path69_0 t) (path69_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 69 6144 t 139 12288
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=99) rfl)
  refine Route.step (joinPaths (path69_2 t) (path69_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 69 6144 t 1117 98304
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=100) rfl)
  refine Route.step (joinPaths (path69_4 t) (path69_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 69 6144 t 3349 294912
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=101) rfl)
  exact Route.finish (joinPaths (path69_6 t) (path69_7 t) (by decide) (by decide))

theorem path4165_0 (t : Nat) :
    Path (X (4165+6144*t)) 3 (14060+20736*t) 2 7 "OEO" := by
  have base : Path 12497 3 14060 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (4165+6144*t)=12497+18432*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path4165_1 (t : Nat) :
    Path (X (4265905+6291456*t)) 13 (14060+20736*t) 2 67 "OEEEEEOEEEEEE" := by
  have base : Path 12797717 13 14060 2 67 "OEEEEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (4265905+6291456*t)=12797717+18874368*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path4165_2 (t : Nat) :
    Path (Y (4265905+6291456*t)) 21 (3243080+4782969*t) 10 69865 "OOOOOOEOOEEOOEEEEEEEE" := by
  have base : Path 115179455 21 3243080 10 69865 "OOOOOOEOOEEOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (4265905+6291456*t)=115179455+169869312*t by unfold Y; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) t

theorem path4165_3 (t : Nat) :
    Path (X (3599355+5308416*t)) 16 (3243080+4782969*t) 9 138119 "OOEEOEOOEOEOEOEO" := by
  have base : Path 10798067 16 3243080 9 138119 "OOEEOEOOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (3599355+5308416*t)=10798067+15925248*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path4165_4 (t : Nat) :
    Path (Y (3599355+5308416*t)) 12 (213536+314928*t) 2 11 "OEEOEEEEEEEE" := by
  have base : Path 97182605 12 213536 2 11 "OEEOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (3599355+5308416*t)=97182605+143327232*t by unfold Y; omega]
  exact liftAffine (z:=34992) base (by decide) (by decide) t

theorem path4165_5 (t : Nat) :
    Path (X (28119+41472*t)) 5 (213536+314928*t) 4 73 "OOOEO" := by
  have base : Path 84359 5 213536 4 73 "OOOEO" := by
    unfold Path; decide +kernel
  rw [show X (28119+41472*t)=84359+124416*t by unfold X; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem path4165_6 (t : Nat) :
    Path (Y (28119+41472*t)) 0 (759233+1119744*t) 0 0 "" := by
  have base : Path 759233 0 759233 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (28119+41472*t)=759233+1119744*t by unfold Y; omega]
  exact liftAffine (z:=1119744) base (by decide) (by decide) t

theorem path4165_7 (t : Nat) :
    Path (X (149971+221184*t)) 4 (759233+1119744*t) 3 23 "OOEO" := by
  have base : Path 449915 4 759233 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (149971+221184*t)=449915+663552*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path4165_8 (t : Nat) :
    Path (Y (149971+221184*t)) 9 (23726+34992*t) 1 1 "OEEEEEEEE" := by
  have base : Path 4049237 9 23726 1 1 "OEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (149971+221184*t)=4049237+5971968*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem path4165_9 (t : Nat) :
    Path (X (199957+294912*t)) 11 (23726+34992*t) 4 1135 "OEOEOEEEEEO" := by
  have base : Path 599873 11 23726 4 1135 "OEOEOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show X (199957+294912*t)=599873+884736*t by unfold X; omega]
  exact liftAffine (z:=432) base (by decide) (by decide) t

theorem path4165_10 (t : Nat) :
    Path (Y (199957+294912*t)) 12 (320294+472392*t) 5 1487 "OOEOEEEEOOEE" := by
  have base : Path 5398859 12 320294 5 1487 "OOEOEEEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (199957+294912*t)=5398859+7962624*t by unfold Y; omega]
  exact liftAffine (z:=1944) base (by decide) (by decide) t

theorem path4165_11 (t : Nat) :
    Path (Y (4165+6144*t)) 8 (320294+472392*t) 6 989 "OOEOOOEO" := by
  have base : Path 112475 8 320294 6 989 "OOEOOOEO" := by
    unfold Path; decide +kernel
  rw [show Y (4165+6144*t)=112475+165888*t by unfold Y; omega]
  exact liftAffine (z:=648) base (by decide) (by decide) t

theorem route4165 (t : Nat) : Route (4165+6144*t) 21 (X (4165+6144*t)) 5 := by
  refine Route.step (joinPaths (path4165_0 t) (path4165_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 4165 6144 t 4265905 6291456
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=102) rfl)
  refine Route.step (joinPaths (path4165_2 t) (path4165_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 4165 6144 t 3599355 5308416
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=103) rfl)
  refine Route.step (joinPaths (path4165_4 t) (path4165_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 4165 6144 t 28119 41472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=104) rfl)
  refine Route.step (joinPaths (path4165_6 t) (path4165_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 4165 6144 t 149971 221184
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=105) rfl)
  refine Route.step (joinPaths (path4165_8 t) (path4165_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 4165 6144 t 199957 294912
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=106) rfl)
  exact Route.finish (joinPaths (path4165_10 t) (path4165_11 t) (by decide) (by decide))

end P53Local521
