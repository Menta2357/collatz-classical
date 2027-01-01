import Gate92V7Last22

namespace Gate92V7Ranked
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open P53Balance (NewDown newRank weights522)
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def RankedCut (i : Nat) : Prop := SixGate.Cut i ∨ RankGate.Cut i

private def SourceOK (j : Nat) : Prop :=
  j%2048≠167 ∧ j%2048≠1021 ∧ ¬Full2065.Full j

private def Lower (i : Nat) : Prop :=
  ∀ j, LiveNow j → ¬SixGate.Base j → NewDown i j → SourceOK j → Transfer j

private def Solves (domain : Nat → Prop) : Prop :=
  ∀ i, domain i → LiveNow i → ¬SixGate.Base i → Lower i → Transfer i

private theorem geometry (b d t : Nat)
    (h167 : b%Nat.gcd d 2048 ≠ 167%Nat.gcd d 2048)
    (h1021 : b%Nat.gcd d 2048 ≠ 1021%Nat.gcd d 2048)
    (hFull : b%Nat.gcd d 463856467968 ≠ 2065%Nat.gcd d 463856467968) :
    SourceOK (b+d*t) :=
  ⟨P53Three.affineAvoid (t:=t) h167, P53Three.affineAvoid (t:=t) h1021,
    JointGate92V7Last22Guard.avoid42 b d t hFull⟩

namespace SixGateCalls
open SixGate
theorem localBranch0_0 (t : Nat) (ih : Lower (2089+7247757312*t)) : Transfer (2089+7247757312*t) := by
  have p0 := ih (219+764411904*t) (safe1 t).1 (safe1 t).2 (AutoRank.sound weights522 ⟨2089,7247757312,219,764411904⟩ (by decide +kernel) t) (geometry 219 764411904 t (by decide) (by decide) (by decide))
  have p1 := ih (313+1088391168*t) (safe2 t).1 (safe2 t).2 (AutoRank.sound weights522 ⟨2089,7247757312,313,1088391168⟩ (by decide +kernel) t) (geometry 313 1088391168 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2089,7247757312⟩) 17 (xp ⟨219,764411904⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨219,764411904⟩) 12 (xp ⟨313,1088391168⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨313,1088391168⟩) 8 (yp ⟨2089,7247757312⟩) 25 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localSolved0 : Solves (Part .p0) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch0_0 t

theorem localBranch1_0 (t : Nat) (ih : Lower (2587+463856467968*t)) : Transfer (2587+463856467968*t) := by
  have p0 := ih (327+57982058496*t) (safe4 t).1 (safe4 t).2 (AutoRank.sound weights522 ⟨2587,463856467968,327,57982058496⟩ (by decide +kernel) t) (geometry 327 57982058496 t (by decide) (by decide) (by decide))
  have p1 := ih (135+24461180928*t) (safe5 t).1 (safe5 t).2 (AutoRank.sound weights522 ⟨2587,463856467968,135,24461180928⟩ (by decide +kernel) t) (geometry 135 24461180928 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2587,463856467968⟩) 25 (xp ⟨327,57982058496⟩) 22 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨327,57982058496⟩) 18 (xp ⟨135,24461180928⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨135,24461180928⟩) 25 (yp ⟨2587,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localSolved1 : Solves (Part .p1) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch1_0 t

theorem localBranch2_0 (t : Nat) (ih : Lower (2427+260919263232*t)) : Transfer (2427+260919263232*t) := by
  have p0 := ih (261+28991029248*t) (safe7 t).1 (safe7 t).2 (AutoRank.sound weights522 ⟨2427,260919263232,261,28991029248⟩ (by decide +kernel) t) (geometry 261 28991029248 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2427,260919263232⟩) 20 (xp ⟨261,28991029248⟩) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨261,28991029248⟩) 27 (yp ⟨2427,260919263232⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem localBranch2_1 (t : Nat) (ih : Lower (86973090171+260919263232*t)) : Transfer (86973090171+260919263232*t) := by
  have p0 := ih (6442451115+19327352832*t) (safe8 t).1 (safe8 t).2 (AutoRank.sound weights522 ⟨86973090171,260919263232,6442451115,19327352832⟩ (by decide +kernel) t) (geometry 6442451115 19327352832 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨86973090171,260919263232⟩) 20 (xp ⟨6442451115,19327352832⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨6442451115,19327352832⟩) 31 (yp ⟨86973090171,260919263232⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem localBranch2_2 (t : Nat) (ih : Lower (173946177915+260919263232*t)) : Transfer (173946177915+260919263232*t) := by
  have p0 := ih (12884902059+19327352832*t) (safe9 t).1 (safe9 t).2 (AutoRank.sound weights522 ⟨173946177915,260919263232,12884902059,19327352832⟩ (by decide +kernel) t) (geometry 12884902059 19327352832 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨173946177915,260919263232⟩) 20 (xp ⟨12884902059,19327352832⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨12884902059,19327352832⟩) 31 (yp ⟨173946177915,260919263232⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem localBranch2_3 (t : Nat) (ih : Lower (28991031675+86973087744*t)) : Transfer (28991031675+86973087744*t) := by
  have p0 := ih (3221225733+9663676416*t) (safe10 t).1 (safe10 t).2 (AutoRank.sound weights522 ⟨28991031675,86973087744,3221225733,9663676416⟩ (by decide +kernel) t) (geometry 3221225733 9663676416 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨28991031675,86973087744⟩) 20 (xp ⟨3221225733,9663676416⟩) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨3221225733,9663676416⟩) 27 (yp ⟨28991031675,86973087744⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem localBranch2_4 (t : Nat) (ih : Lower (57982060923+86973087744*t)) : Transfer (57982060923+86973087744*t) := by
  have p0 := ih (4294967467+6442450944*t) (safe11 t).1 (safe11 t).2 (AutoRank.sound weights522 ⟨57982060923,86973087744,4294967467,6442450944⟩ (by decide +kernel) t) (geometry 4294967467 6442450944 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨57982060923,86973087744⟩) 20 (xp ⟨4294967467,6442450944⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨4294967467,6442450944⟩) 31 (yp ⟨57982060923,86973087744⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem localSolved2 : Solves (Part .p2) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%9=0
  · have eq : origin .p2 t=2427+260919263232*(t/9) := by
      change 2427+28991029248*t=2427+260919263232*(t/9)
      omega
    rw [eq]
    exact localBranch2_0 (t/9)
  by_cases h1 : t%9=3
  · have eq : origin .p2 t=86973090171+260919263232*(t/9) := by
      change 2427+28991029248*t=86973090171+260919263232*(t/9)
      omega
    rw [eq]
    exact localBranch2_1 (t/9)
  by_cases h2 : t%9=6
  · have eq : origin .p2 t=173946177915+260919263232*(t/9) := by
      change 2427+28991029248*t=173946177915+260919263232*(t/9)
      omega
    rw [eq]
    exact localBranch2_2 (t/9)
  by_cases h3 : t%3=1
  · have eq : origin .p2 t=28991031675+86973087744*(t/3) := by
      change 2427+28991029248*t=28991031675+86973087744*(t/3)
      omega
    rw [eq]
    exact localBranch2_3 (t/3)
  have eq : origin .p2 t=57982060923+86973087744*(t/3) := by
    change 2427+28991029248*t=57982060923+86973087744*(t/3)
    omega
  rw [eq]
  exact localBranch2_4 (t/3)
theorem localBranch3_0 (t : Nat) (ih : Lower (2661+3710851743744*t)) : Transfer (2661+3710851743744*t) := by
  have p0 := ih (315+440301256704*t) (safe13 t).1 (safe13 t).2 (AutoRank.sound weights522 ⟨2661,3710851743744,315,440301256704⟩ (by decide +kernel) t) (geometry 315 440301256704 t (by decide) (by decide) (by decide))
  have p1 := ih (189+264479053824*t) (safe14 t).1 (safe14 t).2 (AutoRank.sound weights522 ⟨2661,3710851743744,189,264479053824⟩ (by decide +kernel) t) (geometry 189 264479053824 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2661,3710851743744⟩) 22 (xp ⟨315,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨315,440301256704⟩) 18 (xp ⟨189,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨189,264479053824⟩) 0 (yp ⟨2661,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch3_1 (t : Nat) (ih : Lower (1855425874533+3710851743744*t)) : Transfer (1855425874533+3710851743744*t) := by
  have p0 := ih (220150628667+440301256704*t) (safe15 t).1 (safe15 t).2 (AutoRank.sound weights522 ⟨1855425874533,3710851743744,220150628667,440301256704⟩ (by decide +kernel) t) (geometry 220150628667 440301256704 t (by decide) (by decide) (by decide))
  have p1 := ih (132239527101+264479053824*t) (safe16 t).1 (safe16 t).2 (AutoRank.sound weights522 ⟨1855425874533,3710851743744,132239527101,264479053824⟩ (by decide +kernel) t) (geometry 132239527101 264479053824 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨1855425874533,3710851743744⟩) 22 (xp ⟨220150628667,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨220150628667,440301256704⟩) 18 (xp ⟨132239527101,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨132239527101,264479053824⟩) 0 (yp ⟨1855425874533,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch3_2 (t : Nat) (ih : Lower (927712938597+3710851743744*t)) : Transfer (927712938597+3710851743744*t) := by
  have p0 := ih (110075314491+440301256704*t) (safe17 t).1 (safe17 t).2 (AutoRank.sound weights522 ⟨927712938597,3710851743744,110075314491,440301256704⟩ (by decide +kernel) t) (geometry 110075314491 440301256704 t (by decide) (by decide) (by decide))
  have p1 := ih (66119763645+264479053824*t) (safe18 t).1 (safe18 t).2 (AutoRank.sound weights522 ⟨927712938597,3710851743744,66119763645,264479053824⟩ (by decide +kernel) t) (geometry 66119763645 264479053824 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨927712938597,3710851743744⟩) 22 (xp ⟨110075314491,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨110075314491,440301256704⟩) 18 (xp ⟨66119763645,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨66119763645,264479053824⟩) 0 (yp ⟨927712938597,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch3_3 (t : Nat) (ih : Lower (2783138810469+3710851743744*t)) : Transfer (2783138810469+3710851743744*t) := by
  have p0 := ih (330225942843+440301256704*t) (safe19 t).1 (safe19 t).2 (AutoRank.sound weights522 ⟨2783138810469,3710851743744,330225942843,440301256704⟩ (by decide +kernel) t) (geometry 330225942843 440301256704 t (by decide) (by decide) (by decide))
  have p1 := ih (198359290557+264479053824*t) (safe20 t).1 (safe20 t).2 (AutoRank.sound weights522 ⟨2783138810469,3710851743744,198359290557,264479053824⟩ (by decide +kernel) t) (geometry 198359290557 264479053824 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2783138810469,3710851743744⟩) 22 (xp ⟨330225942843,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨330225942843,440301256704⟩) 18 (xp ⟨198359290557,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨198359290557,264479053824⟩) 0 (yp ⟨2783138810469,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch3_4 (t : Nat) (ih : Lower (463856470629+3710851743744*t)) : Transfer (463856470629+3710851743744*t) := by
  have p0 := ih (55037657403+440301256704*t) (safe21 t).1 (safe21 t).2 (AutoRank.sound weights522 ⟨463856470629,3710851743744,55037657403,440301256704⟩ (by decide +kernel) t) (geometry 55037657403 440301256704 t (by decide) (by decide) (by decide))
  have p1 := ih (33059881917+264479053824*t) (safe22 t).1 (safe22 t).2 (AutoRank.sound weights522 ⟨463856470629,3710851743744,33059881917,264479053824⟩ (by decide +kernel) t) (geometry 33059881917 264479053824 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨463856470629,3710851743744⟩) 22 (xp ⟨55037657403,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨55037657403,440301256704⟩) 18 (xp ⟨33059881917,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨33059881917,264479053824⟩) 0 (yp ⟨463856470629,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch3_5 (t : Nat) (ih : Lower (2319282342501+3710851743744*t)) : Transfer (2319282342501+3710851743744*t) := by
  have p0 := ih (275188285755+440301256704*t) (safe23 t).1 (safe23 t).2 (AutoRank.sound weights522 ⟨2319282342501,3710851743744,275188285755,440301256704⟩ (by decide +kernel) t) (geometry 275188285755 440301256704 t (by decide) (by decide) (by decide))
  have p1 := ih (165299408829+264479053824*t) (safe24 t).1 (safe24 t).2 (AutoRank.sound weights522 ⟨2319282342501,3710851743744,165299408829,264479053824⟩ (by decide +kernel) t) (geometry 165299408829 264479053824 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2319282342501,3710851743744⟩) 22 (xp ⟨275188285755,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨275188285755,440301256704⟩) 18 (xp ⟨165299408829,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨165299408829,264479053824⟩) 0 (yp ⟨2319282342501,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch3_6 (t : Nat) (ih : Lower (1391569406565+3710851743744*t)) : Transfer (1391569406565+3710851743744*t) := by
  have p0 := ih (165112971579+440301256704*t) (safe25 t).1 (safe25 t).2 (AutoRank.sound weights522 ⟨1391569406565,3710851743744,165112971579,440301256704⟩ (by decide +kernel) t) (geometry 165112971579 440301256704 t (by decide) (by decide) (by decide))
  have p1 := ih (99179645373+264479053824*t) (safe26 t).1 (safe26 t).2 (AutoRank.sound weights522 ⟨1391569406565,3710851743744,99179645373,264479053824⟩ (by decide +kernel) t) (geometry 99179645373 264479053824 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨1391569406565,3710851743744⟩) 22 (xp ⟨165112971579,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨165112971579,440301256704⟩) 18 (xp ⟨99179645373,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨99179645373,264479053824⟩) 0 (yp ⟨1391569406565,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch3_7 (t : Nat) (ih : Lower (3246995278437+3710851743744*t)) : Transfer (3246995278437+3710851743744*t) := by
  have p0 := ih (385263599931+440301256704*t) (safe27 t).1 (safe27 t).2 (AutoRank.sound weights522 ⟨3246995278437,3710851743744,385263599931,440301256704⟩ (by decide +kernel) t) (geometry 385263599931 440301256704 t (by decide) (by decide) (by decide))
  have p1 := ih (231419172285+264479053824*t) (safe28 t).1 (safe28 t).2 (AutoRank.sound weights522 ⟨3246995278437,3710851743744,231419172285,264479053824⟩ (by decide +kernel) t) (geometry 231419172285 264479053824 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨3246995278437,3710851743744⟩) 22 (xp ⟨385263599931,440301256704⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨385263599931,440301256704⟩) 18 (xp ⟨231419172285,264479053824⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨231419172285,264479053824⟩) 0 (yp ⟨3246995278437,3710851743744⟩) 26 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localSolved3 : Solves (Part .p3) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%8=0
  · have eq : origin .p3 t=2661+3710851743744*(t/8) := by
      change 2661+463856467968*t=2661+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch3_0 (t/8)
  by_cases h1 : t%8=4
  · have eq : origin .p3 t=1855425874533+3710851743744*(t/8) := by
      change 2661+463856467968*t=1855425874533+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch3_1 (t/8)
  by_cases h2 : t%8=2
  · have eq : origin .p3 t=927712938597+3710851743744*(t/8) := by
      change 2661+463856467968*t=927712938597+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch3_2 (t/8)
  by_cases h3 : t%8=6
  · have eq : origin .p3 t=2783138810469+3710851743744*(t/8) := by
      change 2661+463856467968*t=2783138810469+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch3_3 (t/8)
  by_cases h4 : t%8=1
  · have eq : origin .p3 t=463856470629+3710851743744*(t/8) := by
      change 2661+463856467968*t=463856470629+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch3_4 (t/8)
  by_cases h5 : t%8=5
  · have eq : origin .p3 t=2319282342501+3710851743744*(t/8) := by
      change 2661+463856467968*t=2319282342501+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch3_5 (t/8)
  by_cases h6 : t%8=3
  · have eq : origin .p3 t=1391569406565+3710851743744*(t/8) := by
      change 2661+463856467968*t=1391569406565+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch3_6 (t/8)
  have eq : origin .p3 t=3246995278437+3710851743744*(t/8) := by
    change 2661+463856467968*t=3246995278437+3710851743744*(t/8)
    omega
  rw [eq]
  exact localBranch3_7 (t/8)
theorem localBranch4_0 (t : Nat) (ih : Lower (2593+463856467968*t)) : Transfer (2593+463856467968*t) := by
  have p0 := ih (373+51539607552*t) (safe30 t).1 (safe30 t).2 (AutoRank.sound weights522 ⟨2593,463856467968,373,51539607552⟩ (by decide +kernel) t) (geometry 373 51539607552 t (by decide) (by decide) (by decide))
  have p1 := ih (373+57982058496*t) (safe31 t).1 (safe31 t).2 (AutoRank.sound weights522 ⟨2593,463856467968,373,57982058496⟩ (by decide +kernel) t) (geometry 373 57982058496 t (by decide) (by decide) (by decide))
  have p2 := ih (373+65229815808*t) (safe32 t).1 (safe32 t).2 (AutoRank.sound weights522 ⟨2593,463856467968,373,65229815808⟩ (by decide +kernel) t) (geometry 373 65229815808 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2593,463856467968⟩) 30 (xp ⟨373,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨373,51539607552⟩) 28 (xp ⟨373,57982058496⟩) 25 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨373,57982058496⟩) 28 (xp ⟨373,65229815808⟩) 25 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨373,65229815808⟩) 28 (yp ⟨2593,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h3
  exact fun hx => (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))

theorem localSolved4 : Solves (Part .p4) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch4_0 t

theorem localBranch5_0 (t : Nat) (ih : Lower (2203+1855425871872*t)) : Transfer (2203+1855425871872*t) := by
  have p0 := ih (219+154618822656*t) (safe34 t).1 (safe34 t).2 (AutoRank.sound weights522 ⟨2203,1855425871872,219,154618822656⟩ (by decide +kernel) t) (geometry 219 154618822656 t (by decide) (by decide) (by decide))
  have p1 := ih (375+260919263232*t) (safe35 t).1 (safe35 t).2 (AutoRank.sound weights522 ⟨2203,1855425871872,375,260919263232⟩ (by decide +kernel) t) (geometry 375 260919263232 t (by decide) (by decide) (by decide))
  have p2 := ih (183+154618822656*t) (safe36 t).1 (safe36 t).2 (AutoRank.sound weights522 ⟨2203,1855425871872,183,154618822656⟩ (by decide +kernel) t) (geometry 183 154618822656 t (by decide) (by decide) (by decide))
  have p3 := ih (219+185752092672*t) (safe37 t).1 (safe37 t).2 (AutoRank.sound weights522 ⟨2203,1855425871872,219,185752092672⟩ (by decide +kernel) t) (geometry 219 185752092672 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2203,1855425871872⟩) 36 (xp ⟨219,154618822656⟩) 34 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨219,154618822656⟩) 26 (xp ⟨375,260919263232⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨375,260919263232⟩) 23 (xp ⟨183,154618822656⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨183,154618822656⟩) 25 (xp ⟨219,185752092672⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨219,185752092672⟩) 15 (yp ⟨2203,1855425871872⟩) 31 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem localBranch5_1 (t : Nat) (ih : Lower (927712938139+3710851743744*t)) : Transfer (927712938139+3710851743744*t) := by
  have p0 := ih (65229816057+260919263232*t) (safe38 t).1 (safe38 t).2 (AutoRank.sound weights522 ⟨927712938139,3710851743744,65229816057,260919263232⟩ (by decide +kernel) t) (geometry 65229816057 260919263232 t (by decide) (by decide) (by decide))
  have p1 := ih (97844724087+391378894848*t) (safe39 t).1 (safe39 t).2 (AutoRank.sound weights522 ⟨927712938139,3710851743744,97844724087,391378894848⟩ (by decide +kernel) t) (geometry 97844724087 391378894848 t (by decide) (by decide) (by decide))
  have p2 := ih (77309411511+309237645312*t) (safe40 t).1 (safe40 t).2 (AutoRank.sound weights522 ⟨927712938139,3710851743744,77309411511,309237645312⟩ (by decide +kernel) t) (geometry 77309411511 309237645312 t (by decide) (by decide) (by decide))
  have p3 := ih (92876046555+371504185344*t) (safe41 t).1 (safe41 t).2 (AutoRank.sound weights522 ⟨927712938139,3710851743744,92876046555,371504185344⟩ (by decide +kernel) t) (geometry 92876046555 371504185344 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨927712938139,3710851743744⟩) 37 (xp ⟨65229816057,260919263232⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨65229816057,260919263232⟩) 29 (xp ⟨97844724087,391378894848⟩) 28 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨97844724087,391378894848⟩) 25 (xp ⟨77309411511,309237645312⟩) 31 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨77309411511,309237645312⟩) 25 (xp ⟨92876046555,371504185344⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨92876046555,371504185344⟩) 15 (yp ⟨927712938139,3710851743744⟩) 31 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem localBranch5_2 (t : Nat) (ih : Lower (2783138810011+7421703487488*t)) : Transfer (2783138810011+7421703487488*t) := by
  have p0 := ih (231928234167+618475290624*t) (safe42 t).1 (safe42 t).2 (AutoRank.sound weights522 ⟨2783138810011,7421703487488,231928234167,618475290624⟩ (by decide +kernel) t) (geometry 231928234167 618475290624 t (by decide) (by decide) (by decide))
  have p1 := ih (278628139227+743008370688*t) (safe43 t).1 (safe43 t).2 (AutoRank.sound weights522 ⟨2783138810011,7421703487488,278628139227,743008370688⟩ (by decide +kernel) t) (geometry 278628139227 743008370688 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2783138810011,7421703487488⟩) 38 (xp ⟨231928234167,618475290624⟩) 36 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨231928234167,618475290624⟩) 25 (xp ⟨278628139227,743008370688⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨278628139227,743008370688⟩) 15 (yp ⟨2783138810011,7421703487488⟩) 31 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch5_3 (t : Nat) (ih : Lower (6493990553755+7421703487488*t)) : Transfer (6493990553755+7421703487488*t) := by
  have p0 := ih (456608710791+521838526464*t) (safe44 t).1 (safe44 t).2 (AutoRank.sound weights522 ⟨6493990553755,7421703487488,456608710791,521838526464⟩ (by decide +kernel) t) (geometry 456608710791 521838526464 t (by decide) (by decide) (by decide))
  have p1 := ih (462838344349+528958107648*t) (safe45 t).1 (safe45 t).2 (AutoRank.sound weights522 ⟨6493990553755,7421703487488,462838344349,528958107648⟩ (by decide +kernel) t) (geometry 462838344349 528958107648 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨6493990553755,7421703487488⟩) 29 (xp ⟨456608710791,521838526464⟩) 22 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨456608710791,521838526464⟩) 29 (xp ⟨462838344349,528958107648⟩) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨462838344349,528958107648⟩) 12 (yp ⟨6493990553755,7421703487488⟩) 38 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch5_4 (t : Nat) (ih : Lower (463856470171+927712935936*t)) : Transfer (463856470171+927712935936*t) := by
  have p0 := ih (1632586759+3265173504*t) (safe46 t).1 (safe46 t).2 (AutoRank.sound weights522 ⟨463856470171,927712935936,1632586759,3265173504⟩ (by decide +kernel) t) (geometry 1632586759 3265173504 t (by decide) (by decide) (by decide))
  have p1 := ih (46438023387+92876046336*t) (safe47 t).1 (safe47 t).2 (AutoRank.sound weights522 ⟨463856470171,927712935936,46438023387,92876046336⟩ (by decide +kernel) t) (geometry 46438023387 92876046336 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨463856470171,927712935936⟩) 25 (xp ⟨1632586759,3265173504⟩) 1 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨1632586759,3265173504⟩) 0 (xp ⟨46438023387,92876046336⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨46438023387,92876046336⟩) 15 (yp ⟨463856470171,927712935936⟩) 31 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localSolved5 : Solves (Part .p5) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%4=0
  · have eq : origin .p5 t=2203+1855425871872*(t/4) := by
      change 2203+463856467968*t=2203+1855425871872*(t/4)
      omega
    rw [eq]
    exact localBranch5_0 (t/4)
  by_cases h1 : t%8=2
  · have eq : origin .p5 t=927712938139+3710851743744*(t/8) := by
      change 2203+463856467968*t=927712938139+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch5_1 (t/8)
  by_cases h2 : t%16=6
  · have eq : origin .p5 t=2783138810011+7421703487488*(t/16) := by
      change 2203+463856467968*t=2783138810011+7421703487488*(t/16)
      omega
    rw [eq]
    exact localBranch5_2 (t/16)
  by_cases h3 : t%16=14
  · have eq : origin .p5 t=6493990553755+7421703487488*(t/16) := by
      change 2203+463856467968*t=6493990553755+7421703487488*(t/16)
      omega
    rw [eq]
    exact localBranch5_3 (t/16)
  have eq : origin .p5 t=463856470171+927712935936*(t/2) := by
    change 2203+463856467968*t=463856470171+927712935936*(t/2)
    omega
  rw [eq]
  exact localBranch5_4 (t/2)

theorem localSolved : Solves SixGate.Cut := by
  rintro i ⟨p,h⟩
  cases p
  · exact localSolved0 i h
  · exact localSolved1 i h
  · exact localSolved2 i h
  · exact localSolved3 i h
  · exact localSolved4 i h
  · exact localSolved5 i h


end SixGateCalls

namespace RankGateCalls
open RankGate
theorem localBranch0_0 (t : Nat) (ih : Lower (2251+463856467968*t)) : Transfer (2251+463856467968*t) := by
  have p0 := ih (373+51539607552*t) (safe1 t).1 (safe1 t).2 (AutoRank.sound weights522 ⟨2251,463856467968,373,51539607552⟩ (by decide +kernel) t) (geometry 373 51539607552 t (by decide) (by decide) (by decide))
  have p1 := ih (373+77309411328*t) (safe2 t).1 (safe2 t).2 (AutoRank.sound weights522 ⟨2251,463856467968,373,77309411328⟩ (by decide +kernel) t) (geometry 373 77309411328 t (by decide) (by decide) (by decide))
  have p2 := ih (151+32614907904*t) (safe3 t).1 (safe3 t).2 (AutoRank.sound weights522 ⟨2251,463856467968,151,32614907904⟩ (by decide +kernel) t) (geometry 151 32614907904 t (by decide) (by decide) (by decide))
  have p3 := ih (261+57982058496*t) (safe4 t).1 (safe4 t).2 (AutoRank.sound weights522 ⟨2251,463856467968,261,57982058496⟩ (by decide +kernel) t) (geometry 261 57982058496 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2251,463856467968⟩) 30 (xp ⟨373,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨373,51539607552⟩) 33 (xp ⟨373,77309411328⟩) 32 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨373,77309411328⟩) 26 (xp ⟨151,32614907904⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨151,32614907904⟩) 16 (xp ⟨261,57982058496⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨261,57982058496⟩) 31 (yp ⟨2251,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem localSolved0 : Solves (Part .p0) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch0_0 t

theorem localBranch1_0 (t : Nat) (ih : Lower (2347+463856467968*t)) : Transfer (2347+463856467968*t) := by
  have p0 := ih (247+48922361856*t) (safe6 t).1 (safe6 t).2 (AutoRank.sound weights522 ⟨2347,463856467968,247,48922361856⟩ (by decide +kernel) t) (geometry 247 48922361856 t (by decide) (by decide) (by decide))
  have p1 := ih (135+27518828544*t) (safe7 t).1 (safe7 t).2 (AutoRank.sound weights522 ⟨2347,463856467968,135,27518828544⟩ (by decide +kernel) t) (geometry 135 27518828544 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2347,463856467968⟩) 8 (xp ⟨247,48922361856⟩) 0 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨247,48922361856⟩) 18 (xp ⟨135,27518828544⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨135,27518828544⟩) 22 (yp ⟨2347,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localSolved1 : Solves (Part .p1) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch1_0 t

theorem localBranch2_0 (t : Nat) (ih : Lower (2367+463856467968*t)) : Transfer (2367+463856467968*t) := by
  have p0 := ih (235+46438023168*t) (safe9 t).1 (safe9 t).2 (AutoRank.sound weights522 ⟨2367,463856467968,235,46438023168⟩ (by decide +kernel) t) (geometry 235 46438023168 t (by decide) (by decide) (by decide))
  have p1 := ih (397+78364164096*t) (safe10 t).1 (safe10 t).2 (AutoRank.sound weights522 ⟨2367,463856467968,397,78364164096⟩ (by decide +kernel) t) (geometry 397 78364164096 t (by decide) (by decide) (by decide))
  have p2 := ih (247+48922361856*t) (safe6 t).1 (safe6 t).2 (AutoRank.sound weights522 ⟨2367,463856467968,247,48922361856⟩ (by decide +kernel) t) (geometry 247 48922361856 t (by decide) (by decide) (by decide))
  have p3 := ih (249+48922361856*t) (safe11 t).1 (safe11 t).2 (AutoRank.sound weights522 ⟨2367,463856467968,249,48922361856⟩ (by decide +kernel) t) (geometry 249 48922361856 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2367,463856467968⟩) 28 (xp ⟨235,46438023168⟩) 12 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨235,46438023168⟩) 7 (xp ⟨397,78364164096⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨397,78364164096⟩) 13 (xp ⟨247,48922361856⟩) 25 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨247,48922361856⟩) 22 (xp ⟨249,48922361856⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨249,48922361856⟩) 5 (yp ⟨2367,463856467968⟩) 13 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem localSolved2 : Solves (Part .p2) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch2_0 t

theorem localBranch3_0 (t : Nat) (ih : Lower (2517+463856467968*t)) : Transfer (2517+463856467968*t) := by
  have p0 := ih (235+43486543872*t) (safe13 t).1 (safe13 t).2 (AutoRank.sound weights522 ⟨2517,463856467968,235,43486543872⟩ (by decide +kernel) t) (geometry 235 43486543872 t (by decide) (by decide) (by decide))
  have p1 := ih (223+41278242816*t) (safe14 t).1 (safe14 t).2 (AutoRank.sound weights522 ⟨2517,463856467968,223,41278242816⟩ (by decide +kernel) t) (geometry 223 41278242816 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2517,463856467968⟩) 26 (xp ⟨235,43486543872⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨235,43486543872⟩) 15 (xp ⟨223,41278242816⟩) 7 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨223,41278242816⟩) 12 (yp ⟨2517,463856467968⟩) 25 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localSolved3 : Solves (Part .p3) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch3_0 t

theorem localBranch4_0 (t : Nat) (ih : Lower (2521+463856467968*t)) : Transfer (2521+463856467968*t) := by
  have p0 := ih (373+51539607552*t) (safe1 t).1 (safe1 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,373,51539607552⟩ (by decide +kernel) t) (geometry 373 51539607552 t (by decide) (by decide) (by decide))
  have p1 := ih (373+57982058496*t) (safe16 t).1 (safe16 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,373,57982058496⟩ (by decide +kernel) t) (geometry 373 57982058496 t (by decide) (by decide) (by decide))
  have p2 := ih (427+77309411328*t) (safe17 t).1 (safe17 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,427,77309411328⟩ (by decide +kernel) t) (geometry 427 77309411328 t (by decide) (by decide) (by decide))
  have p3 := ih (235+43486543872*t) (safe13 t).1 (safe13 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,235,43486543872⟩ (by decide +kernel) t) (geometry 235 43486543872 t (by decide) (by decide) (by decide))
  have p4 := ih (223+41278242816*t) (safe14 t).1 (safe14 t).2 (AutoRank.sound weights522 ⟨2521,463856467968,223,41278242816⟩ (by decide +kernel) t) (geometry 223 41278242816 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2521,463856467968⟩) 30 (xp ⟨373,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨373,51539607552⟩) 28 (xp ⟨373,57982058496⟩) 25 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨373,57982058496⟩) 28 (xp ⟨427,77309411328⟩) 30 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨427,77309411328⟩) 28 (xp ⟨235,43486543872⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨235,43486543872⟩) 15 (xp ⟨223,41278242816⟩) 7 (by decide +kernel) t
  rw [yp_at,xp_at] at h4
  have h5 := shift_meet (yp ⟨223,41278242816⟩) 17 (yp ⟨2521,463856467968⟩) 30 (by decide +kernel) t
  rw [yp_at,yp_at] at h5
  exact fun hx => (h5 (p4 (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))))

theorem localSolved4 : Solves (Part .p4) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch4_0 t

theorem localBranch5_0 (t : Nat) (ih : Lower (2571+463856467968*t)) : Transfer (2571+463856467968*t) := by
  have p0 := ih (219+38654705664*t) (safe19 t).1 (safe19 t).2 (AutoRank.sound weights522 ⟨2571,463856467968,219,38654705664⟩ (by decide +kernel) t) (geometry 219 38654705664 t (by decide) (by decide) (by decide))
  have p1 := ih (457+82556485632*t) (safe20 t).1 (safe20 t).2 (AutoRank.sound weights522 ⟨2571,463856467968,457,82556485632⟩ (by decide +kernel) t) (geometry 457 82556485632 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2571,463856467968⟩) 27 (xp ⟨219,38654705664⟩) 25 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨219,38654705664⟩) 32 (xp ⟨457,82556485632⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨457,82556485632⟩) 0 (yp ⟨2571,463856467968⟩) 12 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localSolved5 : Solves (Part .p5) := by
  rintro i ⟨t,rfl⟩ _ _
  exact localBranch5_0 t

theorem localBranch6_0 (t : Nat) (ih : Lower (2395+927712935936*t)) : Transfer (2395+927712935936*t) := by
  have p0 := ih (373+51539607552*t) (safe1 t).1 (safe1 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,373,51539607552⟩ (by decide +kernel) t) (geometry 373 51539607552 t (by decide) (by decide) (by decide))
  have p1 := ih (373+77309411328*t) (safe2 t).1 (safe2 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,373,77309411328⟩ (by decide +kernel) t) (geometry 373 77309411328 t (by decide) (by decide) (by decide))
  have p2 := ih (373+154618822656*t) (safe22 t).1 (safe22 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,373,154618822656⟩ (by decide +kernel) t) (geometry 373 154618822656 t (by decide) (by decide) (by decide))
  have p3 := ih (75+29386561536*t) (safe23 t).1 (safe23 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,75,29386561536⟩ (by decide +kernel) t) (geometry 75 29386561536 t (by decide) (by decide) (by decide))
  have p4 := ih (223+86973087744*t) (safe24 t).1 (safe24 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,223,86973087744⟩ (by decide +kernel) t) (geometry 223 86973087744 t (by decide) (by decide) (by decide))
  have p5 := ih (151+58773123072*t) (safe25 t).1 (safe25 t).2 (AutoRank.sound weights522 ⟨2395,927712935936,151,58773123072⟩ (by decide +kernel) t) (geometry 151 58773123072 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2395,927712935936⟩) 31 (xp ⟨373,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨373,51539607552⟩) 33 (xp ⟨373,77309411328⟩) 32 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨373,77309411328⟩) 33 (xp ⟨373,154618822656⟩) 34 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨373,154618822656⟩) 31 (xp ⟨75,29386561536⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨75,29386561536⟩) 0 (xp ⟨223,86973087744⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at h4
  have h5 := shift_meet (yp ⟨223,86973087744⟩) 23 (xp ⟨151,58773123072⟩) 5 (by decide +kernel) t
  rw [yp_at,xp_at] at h5
  have h6 := shift_meet (yp ⟨151,58773123072⟩) 11 (yp ⟨2395,927712935936⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h6
  exact fun hx => (h6 (p5 (h5 (p4 (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))))))

theorem localBranch6_1 (t : Nat) (ih : Lower (463856470363+927712935936*t)) : Transfer (463856470363+927712935936*t) := by
  have p0 := ih (25769804149+51539607552*t) (safe26 t).1 (safe26 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,25769804149,51539607552⟩ (by decide +kernel) t) (geometry 25769804149 51539607552 t (by decide) (by decide) (by decide))
  have p1 := ih (51539607925+103079215104*t) (safe27 t).1 (safe27 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,51539607925,103079215104⟩ (by decide +kernel) t) (geometry 51539607925 103079215104 t (by decide) (by decide) (by decide))
  have p2 := ih (77309411701+154618822656*t) (safe28 t).1 (safe28 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,77309411701,154618822656⟩ (by decide +kernel) t) (geometry 77309411701 154618822656 t (by decide) (by decide) (by decide))
  have p3 := ih (14693280843+29386561536*t) (safe29 t).1 (safe29 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,14693280843,29386561536⟩ (by decide +kernel) t) (geometry 14693280843 29386561536 t (by decide) (by decide) (by decide))
  have p4 := ih (43486544095+86973087744*t) (safe30 t).1 (safe30 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,43486544095,86973087744⟩ (by decide +kernel) t) (geometry 43486544095 86973087744 t (by decide) (by decide) (by decide))
  have p5 := ih (29386561687+58773123072*t) (safe31 t).1 (safe31 t).2 (AutoRank.sound weights522 ⟨463856470363,927712935936,29386561687,58773123072⟩ (by decide +kernel) t) (geometry 29386561687 58773123072 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨463856470363,927712935936⟩) 31 (xp ⟨25769804149,51539607552⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨25769804149,51539607552⟩) 33 (xp ⟨51539607925,103079215104⟩) 34 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨51539607925,103079215104⟩) 33 (xp ⟨77309411701,154618822656⟩) 32 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨77309411701,154618822656⟩) 31 (xp ⟨14693280843,29386561536⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨14693280843,29386561536⟩) 0 (xp ⟨43486544095,86973087744⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at h4
  have h5 := shift_meet (yp ⟨43486544095,86973087744⟩) 23 (xp ⟨29386561687,58773123072⟩) 5 (by decide +kernel) t
  rw [yp_at,xp_at] at h5
  have h6 := shift_meet (yp ⟨29386561687,58773123072⟩) 11 (yp ⟨463856470363,927712935936⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h6
  exact fun hx => (h6 (p5 (h5 (p4 (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))))))

theorem localSolved6 : Solves (Part .p6) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%2=0
  · have eq : origin .p6 t=2395+927712935936*(t/2) := by
      change 2395+463856467968*t=2395+927712935936*(t/2)
      omega
    rw [eq]
    exact localBranch6_0 (t/2)
  have eq : origin .p6 t=463856470363+927712935936*(t/2) := by
    change 2395+463856467968*t=463856470363+927712935936*(t/2)
    omega
  rw [eq]
  exact localBranch6_1 (t/2)
theorem localBranch7_0 (t : Nat) (ih : Lower (2557+927712935936*t)) : Transfer (2557+927712935936*t) := by
  have p0 := ih (151+55037657088*t) (safe33 t).1 (safe33 t).2 (AutoRank.sound weights522 ⟨2557,927712935936,151,55037657088⟩ (by decide +kernel) t) (geometry 151 55037657088 t (by decide) (by decide) (by decide))
  have p1 := ih (261+97844723712*t) (safe34 t).1 (safe34 t).2 (AutoRank.sound weights522 ⟨2557,927712935936,261,97844723712⟩ (by decide +kernel) t) (geometry 261 97844723712 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2557,927712935936⟩) 13 (xp ⟨151,55037657088⟩) 1 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨151,55037657088⟩) 16 (xp ⟨261,97844723712⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨261,97844723712⟩) 27 (yp ⟨2557,927712935936⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch7_1 (t : Nat) (ih : Lower (463856470525+927712935936*t)) : Transfer (463856470525+927712935936*t) := by
  have p0 := ih (27518828695+55037657088*t) (safe35 t).1 (safe35 t).2 (AutoRank.sound weights522 ⟨463856470525,927712935936,27518828695,55037657088⟩ (by decide +kernel) t) (geometry 27518828695 55037657088 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨463856470525,927712935936⟩) 13 (xp ⟨27518828695,55037657088⟩) 1 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨27518828695,55037657088⟩) 23 (yp ⟨463856470525,927712935936⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  exact fun hx => (h1 (p0 (h0 hx)))

theorem localSolved7 : Solves (Part .p7) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%2=0
  · have eq : origin .p7 t=2557+927712935936*(t/2) := by
      change 2557+463856467968*t=2557+927712935936*(t/2)
      omega
    rw [eq]
    exact localBranch7_0 (t/2)
  have eq : origin .p7 t=463856470525+927712935936*(t/2) := by
    change 2557+463856467968*t=463856470525+927712935936*(t/2)
    omega
  rw [eq]
  exact localBranch7_1 (t/2)
theorem localBranch8_0 (t : Nat) (ih : Lower (2433+1855425871872*t)) : Transfer (2433+1855425871872*t) := by
  have p0 := ih (151+115964116992*t) (safe37 t).1 (safe37 t).2 (AutoRank.sound weights522 ⟨2433,1855425871872,151,115964116992⟩ (by decide +kernel) t) (geometry 151 115964116992 t (by decide) (by decide) (by decide))
  have p1 := ih (121+92876046336*t) (safe38 t).1 (safe38 t).2 (AutoRank.sound weights522 ⟨2433,1855425871872,121,92876046336⟩ (by decide +kernel) t) (geometry 121 92876046336 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2433,1855425871872⟩) 19 (xp ⟨151,115964116992⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨151,115964116992⟩) 13 (xp ⟨121,92876046336⟩) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨121,92876046336⟩) 19 (yp ⟨2433,1855425871872⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch8_1 (t : Nat) (ih : Lower (927712938369+1855425871872*t)) : Transfer (927712938369+1855425871872*t) := by
  have p0 := ih (57982058647+115964116992*t) (safe39 t).1 (safe39 t).2 (AutoRank.sound weights522 ⟨927712938369,1855425871872,57982058647,115964116992⟩ (by decide +kernel) t) (geometry 57982058647 115964116992 t (by decide) (by decide) (by decide))
  have p1 := ih (17414258733+34828517376*t) (safe40 t).1 (safe40 t).2 (AutoRank.sound weights522 ⟨927712938369,1855425871872,17414258733,34828517376⟩ (by decide +kernel) t) (geometry 17414258733 34828517376 t (by decide) (by decide) (by decide))
  have p2 : Transfer (44079842419+88159684608*t) := by
    by_cases dr : Base0Direct27.Direct (44079842419+88159684608*t)
    · exact Base0Direct27.transfer _ dr
    exact ih (44079842419+88159684608*t) (safe41 t dr).1 (safe41 t dr).2 (AutoRank.sound weights522 ⟨927712938369,1855425871872,44079842419,88159684608⟩ (by decide +kernel) t) (geometry 44079842419 88159684608 t (by decide) (by decide) (by decide))
  have p3 := ih (146767085949+293534171136*t) (safe42 t).1 (safe42 t).2 (AutoRank.sound weights522 ⟨927712938369,1855425871872,146767085949,293534171136⟩ (by decide +kernel) t) (geometry 146767085949 293534171136 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨927712938369,1855425871872⟩) 19 (xp ⟨57982058647,115964116992⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨57982058647,115964116992⟩) 16 (xp ⟨17414258733,34828517376⟩) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨17414258733,34828517376⟩) 9 (xp ⟨44079842419,88159684608⟩) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨44079842419,88159684608⟩) 8 (xp ⟨146767085949,293534171136⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨146767085949,293534171136⟩) 27 (yp ⟨927712938369,1855425871872⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem localBranch8_2 (t : Nat) (ih : Lower (463856470401+3710851743744*t)) : Transfer (463856470401+3710851743744*t) := by
  have p0 := ih (28991029399+231928233984*t) (safe43 t).1 (safe43 t).2 (AutoRank.sound weights522 ⟨463856470401,3710851743744,28991029399,231928233984⟩ (by decide +kernel) t) (geometry 28991029399 231928233984 t (by decide) (by decide) (by decide))
  have p1 := ih (23219011705+185752092672*t) (safe44 t).1 (safe44 t).2 (AutoRank.sound weights522 ⟨463856470401,3710851743744,23219011705,185752092672⟩ (by decide +kernel) t) (geometry 23219011705 185752092672 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨463856470401,3710851743744⟩) 19 (xp ⟨28991029399,231928233984⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨28991029399,231928233984⟩) 13 (xp ⟨23219011705,185752092672⟩) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨23219011705,185752092672⟩) 20 (yp ⟨463856470401,3710851743744⟩) 37 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch8_3 (t : Nat) (ih : Lower (2319282342273+3710851743744*t)) : Transfer (2319282342273+3710851743744*t) := by
  have p0 := ih (144955146391+231928233984*t) (safe45 t).1 (safe45 t).2 (AutoRank.sound weights522 ⟨2319282342273,3710851743744,144955146391,231928233984⟩ (by decide +kernel) t) (geometry 144955146391 231928233984 t (by decide) (by decide) (by decide))
  have p1 := ih (366917714301+587068342272*t) (safe46 t).1 (safe46 t).2 (AutoRank.sound weights522 ⟨2319282342273,3710851743744,366917714301,587068342272⟩ (by decide +kernel) t) (geometry 366917714301 587068342272 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨2319282342273,3710851743744⟩) 19 (xp ⟨144955146391,231928233984⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨144955146391,231928233984⟩) 32 (xp ⟨366917714301,587068342272⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨366917714301,587068342272⟩) 28 (yp ⟨2319282342273,3710851743744⟩) 37 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  exact fun hx => (h2 (p1 (h1 (p0 (h0 hx)))))

theorem localBranch8_4 (t : Nat) (ih : Lower (1391569406337+3710851743744*t)) : Transfer (1391569406337+3710851743744*t) := by
  have p0 := ih (173946175861+463856467968*t) (safe47 t).1 (safe47 t).2 (AutoRank.sound weights522 ⟨1391569406337,3710851743744,173946175861,463856467968⟩ (by decide +kernel) t) (geometry 173946175861 463856467968 t (by decide) (by decide) (by decide))
  have p1 := ih (97844723895+260919263232*t) (safe48 t).1 (safe48 t).2 (AutoRank.sound weights522 ⟨1391569406337,3710851743744,97844723895,260919263232⟩ (by decide +kernel) t) (geometry 97844723895 260919263232 t (by decide) (by decide) (by decide))
  have p2 := ih (139314069753+371504185344*t) (safe49 t).1 (safe49 t).2 (AutoRank.sound weights522 ⟨1391569406337,3710851743744,139314069753,371504185344⟩ (by decide +kernel) t) (geometry 139314069753 371504185344 t (by decide) (by decide) (by decide))
  have p3 := ih (33059881785+88159684608*t) (safe50 t).1 (safe50 t).2 (AutoRank.sound weights522 ⟨1391569406337,3710851743744,33059881785,88159684608⟩ (by decide +kernel) t) (geometry 33059881785 88159684608 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨1391569406337,3710851743744⟩) 33 (xp ⟨173946175861,463856467968⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨173946175861,463856467968⟩) 28 (xp ⟨97844723895,260919263232⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨97844723895,260919263232⟩) 29 (xp ⟨139314069753,371504185344⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨139314069753,371504185344⟩) 19 (xp ⟨33059881785,88159684608⟩) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨33059881785,88159684608⟩) 8 (yp ⟨1391569406337,3710851743744⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem localBranch8_5 (t : Nat) (ih : Lower (3246995278209+3710851743744*t)) : Transfer (3246995278209+3710851743744*t) := by
  have p0 := ih (405874409845+463856467968*t) (safe51 t).1 (safe51 t).2 (AutoRank.sound weights522 ⟨3246995278209,3710851743744,405874409845,463856467968⟩ (by decide +kernel) t) (geometry 405874409845 463856467968 t (by decide) (by decide) (by decide))
  have p1 := ih (228304355511+260919263232*t) (safe52 t).1 (safe52 t).2 (AutoRank.sound weights522 ⟨3246995278209,3710851743744,228304355511,260919263232⟩ (by decide +kernel) t) (geometry 228304355511 260919263232 t (by decide) (by decide) (by decide))
  have p2 := ih (325066162425+371504185344*t) (safe53 t).1 (safe53 t).2 (AutoRank.sound weights522 ⟨3246995278209,3710851743744,325066162425,371504185344⟩ (by decide +kernel) t) (geometry 325066162425 371504185344 t (by decide) (by decide) (by decide))
  have p3 := ih (77139724089+88159684608*t) (safe54 t).1 (safe54 t).2 (AutoRank.sound weights522 ⟨3246995278209,3710851743744,77139724089,88159684608⟩ (by decide +kernel) t) (geometry 77139724089 88159684608 t (by decide) (by decide) (by decide))
  have h0 := shift_meet (xp ⟨3246995278209,3710851743744⟩) 33 (xp ⟨405874409845,463856467968⟩) 30 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨405874409845,463856467968⟩) 28 (xp ⟨228304355511,260919263232⟩) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨228304355511,260919263232⟩) 29 (xp ⟨325066162425,371504185344⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h2
  have h3 := shift_meet (yp ⟨325066162425,371504185344⟩) 19 (xp ⟨77139724089,88159684608⟩) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at h3
  have h4 := shift_meet (yp ⟨77139724089,88159684608⟩) 8 (yp ⟨3246995278209,3710851743744⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h4
  exact fun hx => (h4 (p3 (h3 (p2 (h2 (p1 (h1 (p0 (h0 hx)))))))))

theorem localSolved8 : Solves (Part .p8) := by
  rintro i ⟨t,rfl⟩ _ _
  by_cases h0 : t%4=0
  · have eq : origin .p8 t=2433+1855425871872*(t/4) := by
      change 2433+463856467968*t=2433+1855425871872*(t/4)
      omega
    rw [eq]
    exact localBranch8_0 (t/4)
  by_cases h1 : t%4=2
  · have eq : origin .p8 t=927712938369+1855425871872*(t/4) := by
      change 2433+463856467968*t=927712938369+1855425871872*(t/4)
      omega
    rw [eq]
    exact localBranch8_1 (t/4)
  by_cases h2 : t%8=1
  · have eq : origin .p8 t=463856470401+3710851743744*(t/8) := by
      change 2433+463856467968*t=463856470401+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch8_2 (t/8)
  by_cases h3 : t%8=5
  · have eq : origin .p8 t=2319282342273+3710851743744*(t/8) := by
      change 2433+463856467968*t=2319282342273+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch8_3 (t/8)
  by_cases h4 : t%8=3
  · have eq : origin .p8 t=1391569406337+3710851743744*(t/8) := by
      change 2433+463856467968*t=1391569406337+3710851743744*(t/8)
      omega
    rw [eq]
    exact localBranch8_4 (t/8)
  have eq : origin .p8 t=3246995278209+3710851743744*(t/8) := by
    change 2433+463856467968*t=3246995278209+3710851743744*(t/8)
    omega
  rw [eq]
  exact localBranch8_5 (t/8)

theorem localSolved : Solves RankGate.Cut := by
  rintro i ⟨p,h⟩
  cases p
  · exact localSolved0 i h
  · exact localSolved1 i h
  · exact localSolved2 i h
  · exact localSolved3 i h
  · exact localSolved4 i h
  · exact localSolved5 i h
  · exact localSolved6 i h
  · exact localSolved7 i h
  · exact localSolved8 i h


end RankGateCalls


private theorem together : Solves RankedCut := by
  rintro i (six|rank)
  · exact SixGateCalls.localSolved i six
  · exact RankGateCalls.localSolved i rank

private theorem matureAvoid (i : Nat) (old : ¬Joint1001.Candidate i) (ok : SourceOK i) :
    ¬Cut i := by
  rintro ((k|bridge)|j20|j28)
  · exact ((LTwoK17.oldIff i).mp k).elim old (fun h => ok.1 (LTwoK17.phaseAll h))
  · exact ok.2.1 (LTwoK17.phaseJ bridge)
  · obtain ⟨w,rfl⟩ := j20
    have hh := ok.2.1
    unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at hh
    omega
  · obtain ⟨w,_,rfl⟩ := j28
    have hh := ok.2.1
    unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at hh
    omega

private theorem queryExterior (rem : Rest Gate92V7Last22.WithoutLast22)
    (i : Nat) (live : LiveNow i) (base : ¬SixGate.Base i)
    (ok : SourceOK i) (unranked : ¬RankedCut i) : Transfer i := by
  have common := Gate92V7Last22.remaining_iff_last22.mp rem
  by_cases old : Joint1001.Candidate i
  · rcases old with (((((full|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩)
    · rcases full with level|full
      · obtain hist|⟨k,eq⟩ := (CollatzResidualBase0Rank0P53Level41.accumulated i).mp level
        · exact (base (.inl hist)).elim
        · apply (ok.2.2 _).elim
          refine ⟨2^41*k,?_⟩
          rw [eq]
          unfold Full2065.a
          omega
      · exact (ok.2.2 full).elim
    · exact Gate92V7Historical.paid_c common t
    · exact Gate92V7Historical.paid_k common t
    · exact Gate92V7Historical.paid_p common t
    · exact Gate92V7Historical.paid_q common t
    · exact Gate92V7Historical.paid_u common t
    · exact Gate92V7Historical.paid_v common t
  exact rem i live (fun z => z.elim (matureAvoid i old ok)
    (fun g => g.elim (fun v7 => base (.inr v7)) unranked))

theorem payRanked (rem : Rest Gate92V7Last22.WithoutLast22) (i : Nat)
    (live : LiveNow i) (base : ¬SixGate.Base i) (ranked : RankedCut i) : Transfer i := by
  have pay : ∀ r : Nat, ∀ j, newRank j = r → LiveNow j → ¬SixGate.Base j →
      (RankedCut j ∨ SourceOK j) → Transfer j := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih j eq hi out scope
    by_cases h : RankedCut j
    · apply together j h hi out
      intro k hk keep down ok
      have lt : newRank k < r := by
        unfold NewDown at down
        omega
      exact ih (newRank k) lt k rfl hk keep (.inr ok)
    · exact queryExterior rem j hi out (scope.resolve_left h) h
  exact pay (newRank i) i rfl live base (.inl ranked)

def WithoutRanked (i : Nat) : Prop := Cut i ∨ PortV7TerminalWideUnion.Candidate i

theorem restore_ranked (rem : Rest Gate92V7Last22.WithoutLast22) : Rest WithoutRanked := by
  intro i live outside
  by_cases h : RankedCut i
  · have fresh := h.elim (SixGate.fresh i) (RankGate.fresh i)
    exact payRanked rem i live fresh.2 h
  · exact rem i live (fun z => z.elim (fun a => outside (.inl a))
      (fun a => a.elim (fun v => outside (.inr v)) h))

theorem remaining_iff_ranked :
    Rest WithoutRanked ↔ Rest Gate92V7Last22.WithoutLast22 := by
  constructor
  · intro prev i live outside
    exact prev i live (fun z => z.elim (fun old => outside (.inl old))
      (fun v7 => outside (.inr (.inl v7))))
  · exact restore_ranked

theorem to_common : Rest WithoutRanked ↔ Gate92V7OnMature.RemainingCandidate :=
  remaining_iff_ranked.trans Gate92V7Last22.remaining_iff_last22

end Gate92V7Ranked
