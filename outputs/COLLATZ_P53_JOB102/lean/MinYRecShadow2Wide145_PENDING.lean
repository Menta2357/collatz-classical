import MinYRecDouble1021Active_PENDING
namespace MinYRecShadow2Wide145
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def s : Prog := ⟨3886995107591339607890267225852583129180332301359367854579083399583804213242618398055537,16385732926655957614001098442887860552184938270248614899542295151465076933381425698177024⟩
def h : Prog := ⟨104948867904966169413037215098019744487868972136702932073635251788762713757550696747499498,442414789019710855578029657957972234908993333296712602287641969089557077201298493850779648⟩
def x : Prog := ⟨4691579993291176978336448152274776003712518757732343617393162181471111495385350142,19777482257174440722675457207469891082152426241191294891579835225174892419634692096⟩
def y : Prog := ⟨605871405061161501444216383225813393907923277514112365122162599200614918305237865093454325,2554067282421115194360146339872186551941410715632921136479687248492227310579088537732251648⟩
def j : Prog := ⟨204978257626887049634838310738319813452869086204497914206318851149927175307716204633201,864091384804122764800839175699164521306627604095141801343050720878041166408786120802304⟩
def Xp : Prog := ⟨614934772880661148904514932214959440358607258613493742618956553449781525923148613899605,2592274154412368294402517527097493563919882812285425404029152162634123499226358362406912⟩
def Yp : Prog := ⟨5534412955925950340140634389934634963227465327521443683570608981048033733308337525096447,23330467389711314649622657743877442075278945310568828636262369463707111493037225261662208⟩
def L : Prog := ⟨3518684994968382733752336114206082002784389068299257713044871636103333621539012607,14833111692880830542006592905602418311614319680893471168684876418881169314726019072⟩
def H : Prog := ⟨24788282860714459575874893779269683783051600792834192630976915265836737199516377209,104495676331778315966103878903450701989608781073244439950619431748912396904023371769⟩
theorem sRun : run s 26=some x := by decide +kernel
theorem hRun : run h 26=some y := by decide +kernel
theorem xRun : run x 2=some L := by decide +kernel
theorem XRun : run Xp 19=some L := by decide +kernel
theorem yRun : run y 145=some H := by decide +kernel
theorem YRun : run Yp 162=some H := by decide +kernel
theorem directed (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (w : Nat)
    (T : C (3*j.at w+2) → C (27*j.at w+20)) : C (s.at w) → C (h.at w) := by
  have E1 : Xp.at w=3*j.at w+2 := by simp only [Xp,j,Prog.at];omega
  have E2 : Yp.at w=27*j.at w+20 := by simp only [Yp,j,Prog.at];omega
  rw [←E1,←E2] at T
  have S:=runSound C I w 26 s x sRun
  have R:=runSound C I w 26 h y hRun
  have LL:=runSound C I w 2 x L xRun
  have LX:=runSound C I w 19 Xp L XRun
  have RH:=runSound C I w 145 y H yRun
  have RY:=runSound C I w 162 Yp H YRun
  exact fun hs => R.mpr (RH.mpr (RY.mp (T (LX.mpr (LL.mp (S.mp hs))))))
end MinYRecShadow2Wide145
namespace MinYRecShadow2Wide145Active
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
def t (w : Nat) := 710031114655320567000978499304974772864388277264373+2993155353253689176481146537402947624255349848014848*w
def origin (w : Nat) := 4892624132719100595580604640156552502093329273189746131578813510314179540956045615070276605+20624989260386671623468012595144953880646117485867604537690922049713110660103784150106898432*w
def j : Prog := ⟨204978257626887049634838310738319813452869086204497914206318851149927175307716204633201,864091384804122764800839175699164521306627604095141801343050720878041166408786120802304⟩
theorem origin_at (w : Nat) : Q19Second.org (t w)=origin w := by
  unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.a Rest28Shadow34.ad t origin
  omega
theorem s_at (w : Nat) : Q19Second.z.at (t w)=MinYRecShadow2Wide145.s.at w := by
  simp only [Q19Second.z,Prog.at,t,MinYRecShadow2Wide145.s,WMinPhysicalReuseCore.Prog.at]
  omega
theorem h_at (w : Nat) : Q19Second.highZ.at (t w)=MinYRecShadow2Wide145.h.at w := by
  simp only [Q19Second.highZ,Q19Second.z,Prog.at,t,MinYRecShadow2Wide145.h,WMinPhysicalReuseCore.Prog.at]
  omega
theorem leaf (w : Nat) (get : Get (origin w)) : Transfer (j.at w) := by
  have down : NewDown (origin w) (j.at w) := by
    exact AutoRank.sound weights522 ⟨4892624132719100595580604640156552502093329273189746131578813510314179540956045615070276605,20624989260386671623468012595144953880646117485867604537690922049713110660103784150106898432,j.a,j.d⟩ (by decide +kernel) w
  exact Q19Exact.payExact (p:=j) (w:=w) (by decide +kernel) (by decide +kernel) down
    (by dsimp [j,Prog.at];omega) (by decide +kernel) get
theorem paid (w : Nat) (get : Get (Q19Second.org (t w))) : Transfer (Q19Second.org (t w)) := by
  have g : Get (origin w) := origin_at w ▸ get
  have H := leaf w g
  have B := MinYRecShadow2Wide145.directed Converges MinYRecDouble1021Active.inv w
  have E : j.at w=MinYRecShadow2Wide145.j.at w := by rfl
  unfold Transfer X Y at H
  rw [E] at H
  have core := B H
  have l := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t w)
  have r := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t w)
  rw [s_at] at l
  rw [h_at] at r
  exact Q19Last.transfer_of_bridge _ get (fun h => r (core (l h)))
end MinYRecShadow2Wide145Active
