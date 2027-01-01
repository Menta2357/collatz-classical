import TailLevel41Scope
namespace TailBlind2Outer
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Blind2 (O Root0 Root1 Root2 Root3 Root4 Leaf0 Leaf1 Leaf2 Leaf3 Leaf4 Leaf5 Leaf6 Leaf7)
open Rest28Triple (Get)
open TailSlack48 (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem branch0 (t outer : Nat) (slack : Slack outer (Root0 t)) (get : Get outer) : Transfer (Root0 t) := by
  have h0 := shift_meet (xp ⟨2053,927712935936⟩) 17 (xp ⟨165,73383542784⟩) 7 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨165,73383542784⟩) 25 (yp ⟨2053,927712935936⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p0 : Transfer (Leaf0 t) :=
    Q19Exact.payExact (p:=⟨165,73383542784⟩) (w:=t)
      (by decide +kernel) (by decide +kernel)
      (TailSlack48.down outer _ (TailSlack48.descend outer _ _ slack (Blind2.down0 t)))
      ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩
      (by decide +kernel) get
  unfold Leaf0 at p0
  change Transfer (2053+927712935936*t)
  exact fun hx => h1 (p0 (h0 hx))

theorem branch1 (t outer : Nat) (slack : Slack outer (Root1 t)) (get : Get outer) : Transfer (Root1 t) := by
  have h0 := shift_meet (xp ⟨463856470021,1855425871872⟩) 17 (xp ⟨73383543115,293534171136⟩) 8 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨73383543115,293534171136⟩) 27 (yp ⟨463856470021,1855425871872⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at h1
  have p1 : Transfer (Leaf1 t) :=
    Q19Exact.payExact (p:=⟨73383543115,293534171136⟩) (w:=t)
      (by decide +kernel) (by decide +kernel)
      (TailSlack48.down outer _ (TailSlack48.descend outer _ _ slack (Blind2.down1 t)))
      ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩
      (by decide +kernel) get
  unfold Leaf1 at p1
  change Transfer (463856470021+1855425871872*t)
  exact fun hx => h1 (p1 (h0 hx))

theorem branch2 (t outer : Nat) (slack : Slack outer (Root2 t)) (get : Get outer) : Transfer (Root2 t) := by
  have h0 := shift_meet (xp ⟨1391569405957,7421703487488⟩) 38 (xp ⟨115964117715,618475290624⟩) 36 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨115964117715,618475290624⟩) 35 (xp ⟨86973087877,463856467968⟩) 33 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨86973087877,463856467968⟩) 34 (yp ⟨1391569405957,7421703487488⟩) 38 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p2 : Transfer (Leaf2 t) :=
    Q19Exact.payExact (p:=⟨115964117715,618475290624⟩) (w:=t)
      (by decide +kernel) (by decide +kernel)
      (TailSlack48.down outer _ (TailSlack48.descend outer _ _ slack (Blind2.down2 t)))
      ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩
      (by decide +kernel) get
  unfold Leaf2 at p2
  have p3 : Transfer (Leaf3 t) :=
    Q19Exact.payExact (p:=⟨86973087877,463856467968⟩) (w:=t)
      (by decide +kernel) (by decide +kernel)
      (TailSlack48.down outer _ (TailSlack48.descend outer _ _ slack (Blind2.down3 t)))
      ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩
      (by decide +kernel) get
  unfold Leaf3 at p3
  change Transfer (1391569405957+7421703487488*t)
  exact fun hx => h2 (p3 (h1 (p2 (h0 hx))))

theorem branch3 (t outer : Nat) (slack : Slack outer (Root3 t)) (get : Get outer) : Transfer (Root3 t) := by
  have h0 := shift_meet (xp ⟨5102421149701,7421703487488⟩) 38 (xp ⟨717527974099,1043677052928⟩) 32 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨717527974099,1043677052928⟩) 26 (xp ⟨807218970835,1174136684544⟩) 23 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨807218970835,1174136684544⟩) 29 (yp ⟨5102421149701,7421703487488⟩) 38 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p4 : Transfer (Leaf4 t) :=
    Q19Exact.payExact (p:=⟨717527974099,1043677052928⟩) (w:=t)
      (by decide +kernel) (by decide +kernel)
      (TailSlack48.down outer _ (TailSlack48.descend outer _ _ slack (Blind2.down4 t)))
      ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩
      (by decide +kernel) get
  unfold Leaf4 at p4
  have p5 : Transfer (Leaf5 t) :=
    Q19Exact.payExact (p:=⟨807218970835,1174136684544⟩) (w:=t)
      (by decide +kernel) (by decide +kernel)
      (TailSlack48.down outer _ (TailSlack48.descend outer _ _ slack (Blind2.down5 t)))
      ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩
      (by decide +kernel) get
  unfold Leaf5 at p5
  change Transfer (5102421149701+7421703487488*t)
  exact fun hx => h2 (p5 (h1 (p4 (h0 hx))))

theorem branch4 (t outer : Nat) (slack : Slack outer (Root4 t)) (get : Get outer) : Transfer (Root4 t) := by
  have h0 := shift_meet (xp ⟨3246995277829,3710851743744⟩) 37 (xp ⟨256842400507,293534171136⟩) 27 (by decide +kernel) t
  rw [xp_at,xp_at] at h0
  have h1 := shift_meet (yp ⟨256842400507,293534171136⟩) 23 (xp ⟨270582939825,309237645312⟩) 31 (by decide +kernel) t
  rw [yp_at,xp_at] at h1
  have h2 := shift_meet (yp ⟨270582939825,309237645312⟩) 35 (yp ⟨3246995277829,3710851743744⟩) 37 (by decide +kernel) t
  rw [yp_at,yp_at] at h2
  have p6 : Transfer (Leaf6 t) :=
    Q19Exact.payExact (p:=⟨256842400507,293534171136⟩) (w:=t)
      (by decide +kernel) (by decide +kernel)
      (TailSlack48.down outer _ (TailSlack48.descend outer _ _ slack (Blind2.down6 t)))
      ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩
      (by decide +kernel) get
  unfold Leaf6 at p6
  have p7 : Transfer (Leaf7 t) :=
    Q19Exact.payExact (p:=⟨270582939825,309237645312⟩) (w:=t)
      (by decide +kernel) (by decide +kernel)
      (TailSlack48.down outer _ (TailSlack48.descend outer _ _ slack (Blind2.down7 t)))
      ⟨Q19Exact.notPhase t (by decide +kernel),Q19Exact.notPhase t (by decide +kernel)⟩
      (by decide +kernel) get
  unfold Leaf7 at p7
  change Transfer (3246995277829+3710851743744*t)
  exact fun hx => h2 (p7 (h1 (p6 (h0 hx))))

theorem classes_cover (t : Nat) :
    t%2=0 ∨ t%4=1 ∨ t%16=3 ∨ t%16=11 ∨ t%8=7 := by omega

theorem transferFamily (t outer : Nat) (slack : Slack outer (O t)) (get : Get outer) : Transfer (O t) := by
  by_cases h0 : t%2=0
  · have eq : O t=Root0 (t/2) := by unfold O Root0; omega
    rw [eq]
    exact branch0 (t/2) outer (by rw [←eq]; exact slack) get
  by_cases h1 : t%4=1
  · have eq : O t=Root1 (t/4) := by unfold O Root1; omega
    rw [eq]
    exact branch1 (t/4) outer (by rw [←eq]; exact slack) get
  by_cases h7 : t%8=7
  · have eq : O t=Root4 (t/8) := by unfold O Root4; omega
    rw [eq]
    exact branch4 (t/8) outer (by rw [←eq]; exact slack) get
  by_cases h3 : t%16=3
  · have eq : O t=Root2 (t/16) := by unfold O Root2; omega
    rw [eq]
    exact branch2 (t/16) outer (by rw [←eq]; exact slack) get
  have h11 : t%16=11 := by omega
  have eq : O t=Root3 (t/16) := by unfold O Root3; omega
  rw [eq]
  exact branch3 (t/16) outer (by rw [←eq]; exact slack) get


#print axioms transferFamily
end TailBlind2Outer
