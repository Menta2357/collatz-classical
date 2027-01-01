import P53Bridge73
import CollatzResidualBase0Rank0R107Added135
namespace Nexo51TerminalRepair
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384


private theorem actual {i : Nat} (res : i%2048=51 ∨ i%2048=171 ∨ i%2048=1165)
    (hs : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,h,c,pre,entry,odd,phase⟩
      cases pre <;> try omega
      rename_i q
      have hm : (51+81*q)%16=4 := by omega
      rcases h with _|_|_|k
      · rw [show (2:Nat)^0=1 by decide] at entry
        omega
      · rw [show (2:Nat)^(0+1)=2 by decide] at entry
        omega
      · rw [show (2:Nat)^(0+1+1)=4 by decide] at entry
        rw [show (3:Nat)^(0+1+1)=9 by decide] at phase
        omega
      · have he : 2^(k+1+1+1)*c = 8*(2^k*c) := by
          rw [show k+1+1+1=k+3 by omega, Nat.pow_add, show (2:Nat)^3=8 by decide]
          ac_rfl
        rw [he] at entry
        omega
    · rintro ⟨_,_,_,_,_,rowBank,_,_,_⟩
      cases rowBank <;> unfold A11Favorable.a at res <;> omega
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; omega :
      ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; omega : ¬P53Local49.Target i) ph49




private theorem added135Phase {i : Nat} (h : R107Adaptive.Added135 i) : i%2048=1137 := by
  obtain ⟨t, rfl⟩ := h
  unfold R107Adaptive.index61
  omega
namespace R7
def a (t : Nat) := 18119575603+927712935936*t
def c (t : Nat) := 2866573483+146767085568*t
def d (t : Nat) := 510188493+26121388032*t
theorem bookaX (t : Nat) : Path (X (a t)) 15 (3628007066+185752092672*t) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 54358726811 15 3628007066 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a t) = 54358726811+2783138807808*t by unfold X a; omega]
  exact liftAffine (z:=84934656) book (by decide) (by decide) t
theorem bookcX (t : Nat) : Path (X (c t)) 6 (3628007066+185752092672*t) 3 47 "OOEEEO" := by
  have book : Path 8599720451 6 3628007066 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c t) = 8599720451+440301256704*t by unfold X c; omega]
  exact liftAffine (z:=6879707136) book (by decide) (by decide) t
theorem bookcY (t : Nat) : Path (Y (c t)) 22 (1089631091+55788550416*t) 10 7187675 "OEEOOEOEEEOOEEEEOOEOEO" := by
  have book : Path 77397484061 22 1089631091 10 7187675 "OEEOOEOEEEOOEEEEOOEOEO" := by unfold Path; decide +kernel
  rw [show Y (c t) = 77397484061+3962711310336*t by unfold Y c; omega]
  exact liftAffine (z:=944784) book (by decide) (by decide) t
theorem bookdX (t : Nat) : Path (X (d t)) 10 (1089631091+55788550416*t) 6 1535 "OEOOOOEEEO" := by
  have book : Path 1530565481 10 1089631091 6 1535 "OEOOOOEEEO" := by unfold Path; decide +kernel
  rw [show X (d t) = 1530565481+78364164096*t by unfold X d; omega]
  exact liftAffine (z:=76527504) book (by decide) (by decide) t
theorem bookdY (t : Nat) : Path (Y (d t)) 6 (5811365812+297538935552*t) 3 31 "OOEEOE" := by
  have book : Path 13775089331 6 5811365812 3 31 "OOEEOE" := by unfold Path; decide +kernel
  rw [show Y (d t) = 13775089331+705277476864*t by unfold Y d; omega]
  exact liftAffine (z:=11019960576) book (by decide) (by decide) t
theorem bookaY (t : Nat) : Path (Y (a t)) 27 (5811365812+297538935552*t) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by
  have book : Path 489228541301 27 5811365812 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by unfold Path; decide +kernel
  rw [show Y (a t) = 489228541301+25048249270272*t by unfold Y a; omega]
  exact liftAffine (z:=186624) book (by decide) (by decide) t
theorem booktX (t : Nat) : Path (X (d t)) 14 (612917489+31381059609*t) 8 18935 "OEOOOOEEEOOOEE" := by
  have book : Path 1530565481 14 612917489 8 18935 "OEOOOOEEEOOOEE" := by unfold Path; decide +kernel
  rw [show X (d t) = 1530565481+78364164096*t by unfold X d; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) t
theorem booktY (t : Nat) : Path (Y (d t)) 14 (612917489+31381059609*t) 6 17477 "OOEEOEEEOEEOEO" := by
  have book : Path 13775089331 14 612917489 6 17477 "OOEEOEEEOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (d t) = 13775089331+705277476864*t by unfold Y d; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) t
theorem liveA (t : Nat) : Live (a t) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptA (t : Nat) : ¬R107Adaptive.Added135 (a t) := by
  intro h; have p := added135Phase h; unfold a at p; omega
theorem liveC (t : Nat) : Live (c t) :=
  actual (Or.inr (Or.inl (by unfold c; omega)))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptC (t : Nat) : ¬R107Adaptive.Added135 (c t) := by
  intro h; have p := added135Phase h; unfold c at p; omega
theorem priceC (t : Nat) : NewDown (a t) (c t) :=
  AutoRank.sound weights522 ⟨18119575603,927712935936,2866573483,146767085568⟩ (by decide +kernel) t
theorem directD (t : Nat) : Transfer (d t) :=
  (P53Three.meeting (booktX t) (booktY t)).mp
theorem pays (t : Nat) (hc : Transfer (c t)) : Transfer (a t) := by
  intro hx
  have cx := (P53Three.meeting (bookaX t) (bookcX t)).mp hx
  have dx := (P53Three.meeting (bookcY t) (bookdX t)).mp (hc cx)
  exact (P53Three.meeting (bookdY t) (bookaY t)).mp (directD t dx)
end R7
namespace R11
def a (t : Nat) := 61606119475+7421703487488*t
def c (t : Nat) := 9746280619+1174136684544*t
def d (t : Nat) := 1734628557+208971104256*t
theorem bookaX (t : Nat) : Path (X (a t)) 15 (12335136410+1486016741376*t) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 184818358427 15 12335136410 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a t) = 184818358427+22265110462464*t by unfold X a; omega]
  exact liftAffine (z:=679477248) book (by decide) (by decide) t
theorem bookcX (t : Nat) : Path (X (c t)) 6 (12335136410+1486016741376*t) 3 47 "OOEEEO" := by
  have book : Path 29238841859 6 12335136410 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c t) = 29238841859+3522410053632*t by unfold X c; omega]
  exact liftAffine (z:=55037657088) book (by decide) (by decide) t
theorem bookcY (t : Nat) : Path (Y (c t)) 22 (11114158175+1338925209984*t) 11 20514449 "OEEOOEOEEEOOEEEEOOEOOO" := by
  have book : Path 263149576733 22 11114158175 11 20514449 "OEEOOEOEEEOOEEEEOOEOOO" := by unfold Path; decide +kernel
  rw [show Y (c t) = 263149576733+31701690482688*t by unfold Y c; omega]
  exact liftAffine (z:=7558272) book (by decide) (by decide) t
theorem bookdX (t : Nat) : Path (X (d t)) 10 (11114158175+1338925209984*t) 7 4349 "OEOOOOEEOO" := by
  have book : Path 5203885673 10 11114158175 7 4349 "OEOOOOEEOO" := by unfold Path; decide +kernel
  rw [show X (d t) = 5203885673+626913312768*t by unfold X d; omega]
  exact liftAffine (z:=612220032) book (by decide) (by decide) t
theorem bookdY (t : Nat) : Path (Y (d t)) 6 (19758503416+2380311484416*t) 3 31 "OOEEOE" := by
  have book : Path 46834971059 6 19758503416 3 31 "OOEEOE" := by unfold Path; decide +kernel
  rw [show Y (d t) = 46834971059+5642219814912*t by unfold Y d; omega]
  exact liftAffine (z:=88159684608) book (by decide) (by decide) t
theorem bookaY (t : Nat) : Path (Y (a t)) 27 (19758503416+2380311484416*t) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by
  have book : Path 1663365225845 27 19758503416 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by unfold Path; decide +kernel
  rw [show Y (a t) = 1663365225845+200385994162176*t by unfold Y a; omega]
  exact liftAffine (z:=1492992) book (by decide) (by decide) t
theorem booktX (t : Nat) : Path (X (d t)) 17 (21099534662+2541865828329*t) 12 1272871 "OEOOOOEEOOOOOOOEE" := by
  have book : Path 5203885673 17 21099534662 12 1272871 "OEOOOOEEOOOOOOOEE" := by unfold Path; decide +kernel
  rw [show X (d t) = 5203885673+626913312768*t by unfold X d; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) t
theorem booktY (t : Nat) : Path (Y (d t)) 17 (21099534662+2541865828329*t) 10 1154773 "OOEEOEEEEOOOOOOEO" := by
  have book : Path 46834971059 17 21099534662 10 1154773 "OOEEOEEEEOOOOOOEO" := by unfold Path; decide +kernel
  rw [show Y (d t) = 46834971059+5642219814912*t by unfold Y d; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) t
theorem liveA (t : Nat) : Live (a t) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptA (t : Nat) : ¬R107Adaptive.Added135 (a t) := by
  intro h; have p := added135Phase h; unfold a at p; omega
theorem liveC (t : Nat) : Live (c t) :=
  actual (Or.inr (Or.inl (by unfold c; omega)))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptC (t : Nat) : ¬R107Adaptive.Added135 (c t) := by
  intro h; have p := added135Phase h; unfold c at p; omega
theorem priceC (t : Nat) : NewDown (a t) (c t) :=
  AutoRank.sound weights522 ⟨61606119475,7421703487488,9746280619,1174136684544⟩ (by decide +kernel) t
theorem directD (t : Nat) : Transfer (d t) :=
  (P53Three.meeting (booktX t) (booktY t)).mp
theorem pays (t : Nat) (hc : Transfer (c t)) : Transfer (a t) := by
  intro hx
  have cx := (P53Three.meeting (bookaX t) (bookcX t)).mp hx
  have dx := (P53Three.meeting (bookcY t) (bookdX t)).mp (hc cx)
  exact (P53Three.meeting (bookdY t) (bookaY t)).mp (directD t dx)
end R11
namespace R23
def a (t : Nat) := 76101634099+498062089990157893632*t
theorem bookaX (t : Nat) : Path (X (a t)) 64 (2548199+16677181699666569*t) 30 20004783262552641533 "OOEOOOOEOEEEEEEEOEEOEEOOOEOOOEEEEEOOEOEEEEOEOEOOOEOOEOEEOEEOOOEE" := by
  have book : Path 228304902299 64 2548199 30 20004783262552641533 "OOEOOOOEOEEEEEEEOEEOEEOOOEOOOEEEEEOOEOEEEEOEOEOOOEOOEOEEOEEOOOEE" := by unfold Path; decide +kernel
  rw [show X (a t) = 228304902299+1494186269970473680896*t by unfold X a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) t
theorem bookaY (t : Nat) : Path (Y (a t)) 64 (2548199+16677181699666569*t) 28 20004737508967731611 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEOOEEEOEOOEOEOEEEEEEOEOOOEOEEEEOEO" := by
  have book : Path 2054744120693 64 2548199 28 20004737508967731611 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEEOEOOEEEOEOOEOEOEEEEEEOEOOOEOEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (a t) = 2054744120693+13447676429734263128064*t by unfold Y a; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t
theorem liveA (t : Nat) : Live (a t) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptA (t : Nat) : ¬R107Adaptive.Added135 (a t) := by
  intro h; have p := added135Phase h; unfold a at p; omega
theorem pays (t : Nat) : Transfer (a t) := (P53Three.meeting (bookaX t) (bookaY t)).mp
end R23
namespace R31
def a (t : Nat) := 47110604851+14843406974976*t
def c (t : Nat) := 7453044907+2348273369088*t
def d (t : Nat) := 1326481869+417942208512*t
theorem bookaX (t : Nat) : Path (X (a t)) 15 (9432759962+2972033482752*t) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 141331814555 15 9432759962 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a t) = 141331814555+44530220924928*t by unfold X a; omega]
  exact liftAffine (z:=1358954496) book (by decide) (by decide) t
theorem bookcX (t : Nat) : Path (X (c t)) 6 (9432759962+2972033482752*t) 3 47 "OOEEEO" := by
  have book : Path 22359134723 6 9432759962 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c t) = 22359134723+7044820107264*t by unfold X c; omega]
  exact liftAffine (z:=110075314176) book (by decide) (by decide) t
theorem bookcY (t : Nat) : Path (Y (c t)) 22 (944341097+297538935552*t) 9 1696841 "OEEOOEOEEEOOEEEEOOEOEE" := by
  have book : Path 201232212509 22 944341097 9 1696841 "OEEOOEOEEEOOEEEEOOEOEE" := by unfold Path; decide +kernel
  rw [show Y (c t) = 201232212509+63403380965376*t by unfold Y c; omega]
  exact liftAffine (z:=15116544) book (by decide) (by decide) t
theorem bookdX (t : Nat) : Path (X (d t)) 10 (944341097+297538935552*t) 5 341 "OEOOOOEEEE" := by
  have book : Path 3979445609 10 944341097 5 341 "OEOOOOEEEE" := by unfold Path; decide +kernel
  rw [show X (d t) = 3979445609+1253826625536*t by unfold X d; omega]
  exact liftAffine (z:=1224440064) book (by decide) (by decide) t
theorem bookdY (t : Nat) : Path (Y (d t)) 6 (15109457548+4760622968832*t) 3 31 "OOEEOE" := by
  have book : Path 35815010483 6 15109457548 3 31 "OOEEOE" := by unfold Path; decide +kernel
  rw [show Y (d t) = 35815010483+11284439629824*t by unfold Y d; omega]
  exact liftAffine (z:=176319369216) book (by decide) (by decide) t
theorem bookaY (t : Nat) : Path (Y (a t)) 27 (15109457548+4760622968832*t) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by
  have book : Path 1271986330997 27 15109457548 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOE" := by unfold Path; decide +kernel
  rw [show Y (a t) = 1271986330997+400771988324352*t by unfold Y a; omega]
  exact liftAffine (z:=2985984) book (by decide) (by decide) t
theorem booktX (t : Nat) : Path (X (d t)) 18 (896386277+282429536481*t) 10 432047 "OEOOOOEEEEOEOOOOEE" := by
  have book : Path 3979445609 18 896386277 10 432047 "OEOOOOEEEEOEOOOOEE" := by unfold Path; decide +kernel
  rw [show X (d t) = 3979445609+1253826625536*t by unfold X d; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) t
theorem booktY (t : Nat) : Path (Y (d t)) 18 (896386277+282429536481*t) 8 418925 "OOEEOEEEOOEEEEOOEO" := by
  have book : Path 35815010483 18 896386277 8 418925 "OOEEOEEEOOEEEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (d t) = 35815010483+11284439629824*t by unfold Y d; omega]
  exact liftAffine (z:=43046721) book (by decide) (by decide) t
theorem liveA (t : Nat) : Live (a t) :=
  actual (Or.inl (by unfold a; omega))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptA (t : Nat) : ¬R107Adaptive.Added135 (a t) := by
  intro h; have p := added135Phase h; unfold a at p; omega
theorem liveC (t : Nat) : Live (c t) :=
  actual (Or.inr (Or.inl (by unfold c; omega)))
    (P53Three.affineSafe _ _ t (by unfold P53Three.AffineSafe; decide +kernel))
theorem keptC (t : Nat) : ¬R107Adaptive.Added135 (c t) := by
  intro h; have p := added135Phase h; unfold c at p; omega
theorem priceC (t : Nat) : NewDown (a t) (c t) :=
  AutoRank.sound weights522 ⟨47110604851,14843406974976,7453044907,2348273369088⟩ (by decide +kernel) t
theorem directD (t : Nat) : Transfer (d t) :=
  (P53Three.meeting (booktX t) (booktY t)).mp
theorem pays (t : Nat) (hc : Transfer (c t)) : Transfer (a t) := by
  intro hx
  have cx := (P53Three.meeting (bookaX t) (bookcX t)).mp hx
  have dx := (P53Three.meeting (bookcY t) (bookdX t)).mp (hc cx)
  exact (P53Three.meeting (bookdY t) (bookaY t)).mp (directD t dx)
end R31
end Nexo51TerminalRepair

