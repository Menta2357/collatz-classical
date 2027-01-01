import GapSeven
namespace GapSevenPort
open CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
set_option maxRecDepth 65536
private theorem give {origin j : Nat} (ih : Phase829Operational.Restricted origin) (hf : P53Flex.FlexSafe j)
    (n : ∀ m r, (m,r) ∈ Phase1107DoubleWide.masks → j%m≠r) (price : P53Balance.NewDown origin j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := P53Flex.uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ih j live (fun h => n 2048 1137 (by decide) (Dual51.addedPhase h))
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_ price
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h





theorem via {a u k : Nat} (ex : TerrasClock.orbit (X a) k = 48+64*u)
    (ey : TerrasClock.orbit (Y a) k = 55+64*u) (leaf : Transfer (1+2*u)) : Transfer a := by
  intro hx
  have bx := (converges_shift (X a) k).mpr hx
  rw [ex] at bx
  have h := (converges_shift (48+64*u) 5).mpr bx
  rw [(GapSeven.left u).1,show 5+6*u=X (1+2*u) by unfold X; omega] at h
  have by' := leaf h
  rw [show Y (1+2*u)=47+54*u by unfold Y; omega,← (GapSeven.right u).1] at by'
  have old := (converges_shift (55+64*u) 5).mp by'
  rw [← ey] at old
  exact (converges_shift (Y a) k).mp old

theorem affineLeaf {a ad b bd : Nat} (t : Nat)
    (ih : Phase829Operational.Restricted (a+ad*t))
    (hf : P53Flex.AffineFlex b bd) (hm : Phase1107DoubleWide.MaskOK b bd=true)
    (paid : AutoRank.check P53Balance.weights522 ⟨a,ad,b,bd⟩=true) : Transfer (b+bd*t) :=
  give ih (P53Flex.affineFlex _ _ t hf)
    (fun m r mem => P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem)))
    (AutoRank.sound P53Balance.weights522 ⟨a,ad,b,bd⟩ paid t)

private theorem p85_46X (t : Nat) : Path (X (3510098384649841356568287501090901+1121536121443522767762587207111540736*t)) 100 (415608951556327503664+132794127254125814317056*t) 35 516648370227848400229 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 10530295153949524069704862503272705 100 415608951556327503664 35 516648370227848400229 "OEOEOEOEEOEOOOOOEOEOEEEEOOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOEOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (3510098384649841356568287501090901+1121536121443522767762587207111540736*t)=10530295153949524069704862503272705+3364608364330568303287761621334622208*t by unfold X; omega]
  exact liftAffine (z:=2654208) book (by decide) (by decide) t
private theorem p85_46Y (t : Nat) : Path (Y (3510098384649841356568287501090901+1121536121443522767762587207111540736*t)) 100 (415608951556327503671+132794127254125814317056*t) 33 8873554202114243062583637726815 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEOEOOOOOEOOEOOEOEOOOOOEOOOEEEOEEO" := by
  have book : Path 94772656385545716627343762529454347 100 415608951556327503671 33 8873554202114243062583637726815 "OOEOEEOEOEEOOEEOOEOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEOEOOOOOEOOEOOEOEOOOOOEOOOEEEOEEO" := by unfold Path; decide +kernel
  rw [show Y (3510098384649841356568287501090901+1121536121443522767762587207111540736*t)=94772656385545716627343762529454347+30281475278975114729589854592011599872*t by unfold Y; omega]
  exact liftAffine (z:=23887872) book (by decide) (by decide) t
theorem transfer85_46 (t : Nat) (ih : Phase829Operational.Restricted (3510098384649841356568287501090901+1121536121443522767762587207111540736*t)) : Transfer (3510098384649841356568287501090901+1121536121443522767762587207111540736*t) := by
  apply via (k:=100) (u:=6493889868067617244+2074908238345715848704*t)
  · rw [(p85_46X t).1]; omega
  · rw [(p85_46Y t).1]; omega
  · have leaf := affineLeaf (a:=3510098384649841356568287501090901) (ad:=1121536121443522767762587207111540736) (b:=12987779736135234489) (bd:=4149816476691431697408) t ih
          (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show 1+2*(6493889868067617244+2074908238345715848704*t)=12987779736135234489+4149816476691431697408*t by omega]
    exact leaf
private theorem p1107_30X (t : Nat) : Path (X (3251267780717658761846425437267+11682667931703362164193616740745216*t)) 95 (12318797667731873968+44264709084708604772352*t) 35 537106617863984903 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by
  have book : Path 9753803342152976285539276311803 95 12318797667731873968 35 537106617863984903 "OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOOOOOOOOOOOOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEE" := by unfold Path; decide +kernel
  rw [show X (3251267780717658761846425437267+11682667931703362164193616740745216*t)=9753803342152976285539276311803+35048003795110086492580850222235648*t by unfold X; omega]
  exact liftAffine (z:=884736) book (by decide) (by decide) t
private theorem p1107_30Y (t : Nat) : Path (Y (3251267780717658761846425437267+11682667931703362164193616740745216*t)) 95 (12318797667731873975+44264709084708604772352*t) 33 277298568800451170074134700033 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEOEEOOEEEOOEEEEOOOOOOOEOOOEEOOOOEOEEOEEEEOEEOEOOOO" := by
  have book : Path 87784230079376786569853486806229 95 12318797667731873975 33 277298568800451170074134700033 "OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEEOEOEEOOEEEOOEEEEOOOOOOOEOOOEEOOOOEOEEOEEEEOEEOEOOOO" := by unfold Path; decide +kernel
  rw [show Y (3251267780717658761846425437267+11682667931703362164193616740745216*t)=87784230079376786569853486806229+315432034155990778433227652000120832*t by unfold Y; omega]
  exact liftAffine (z:=7962624) book (by decide) (by decide) t
theorem transfer1107_30 (t : Nat) (ih : Phase829Operational.Restricted (3251267780717658761846425437267+11682667931703362164193616740745216*t)) : Transfer (3251267780717658761846425437267+11682667931703362164193616740745216*t) := by
  apply via (k:=95) (u:=192481213558310530+691636079448571949568*t)
  · rw [(p1107_30X t).1]; omega
  · rw [(p1107_30Y t).1]; omega
  · have leaf := affineLeaf (a:=3251267780717658761846425437267) (ad:=11682667931703362164193616740745216) (b:=384962427116621061) (bd:=1383272158897143899136) t ih
          (by unfold P53Flex.AffineFlex; decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [show 1+2*(192481213558310530+691636079448571949568*t)=384962427116621061+1383272158897143899136*t by omega]
    exact leaf
#print axioms transfer85_46
#print axioms transfer1107_30
end GapSevenPort

