import CollatzResidualBase0T68

/-! Retire the entire W768 support using only transfers outside the enlarged
    support. The five historical books and Remaining65 are inherited unchanged. -/
namespace CollatzResidualBase0W768Complete
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768 (u i j c K start between left right finish dyadic)
open Base0Variable620 (Path liftPath)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def Added (x : Nat) : Prop := ∃ t, x=u t
def Removed (x : Nat) : Prop := CollatzResidualBase0T68.Removed x ∨ Added x
def Remaining0 : Prop := ∀ x, LowRank x → Eligible0 x → ¬Removed x → Transfer x

theorem removed_all (t : Nat) : Removed (u t) := Or.inr ⟨t,rfl⟩
theorem prior_preserved {x : Nat} (h : CollatzResidualBase0T68.Removed x) :
    Removed x := Or.inl h

theorem support32 {x : Nat} (h : Removed x) : x%32=28 := by
  rcases h with old | ⟨t,rfl⟩
  · exact CollatzResidualBase0T68.support32 old
  · unfold u; omega

theorem outside (rem : Remaining0) {x : Nat} (low : LowRank x)
    (el : Eligible0 x) (phase : x%32≠28) : Transfer x := by
  exact rem x low el (fun h => phase (support32 h))

theorem liftAffine {a da b db n o cost z : Nat} {word : String}
    (p : Path a n b o cost word) (ha : da=2^n*z) (hb : db=3^o*z)
    (h : Nat) : Path (a+da*h) n (b+db*h) o cost word := by
  rw [ha,hb]
  simpa only [Nat.mul_assoc] using liftPath p (z*h)

private theorem evenTwo (rem : Remaining0) {x : Nat} (h : x%8=2)
    (ter : ¬3 ∣ x+1) : Transfer x := by
  apply outside rem
  · exact ⟨2,(x+2)/4,by decide,by omega,by omega⟩
  · refine ⟨ter,?_,?_⟩
    · rintro ⟨d,e⟩; omega
    · rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
  · omega

private theorem multipleEight (rem : Remaining0) {x : Nat} (h : x%8=0)
    (ter : ¬3 ∣ x+1) : Transfer x := by
  apply outside rem
  · exact ⟨1,(x+2)/2,by decide,by omega,by omega⟩
  · refine ⟨ter,?_,?_⟩
    · rintro ⟨d,e⟩; omega
    · rintro (⟨a,k,d,e,r,_⟩ | ⟨a,_,_,e,_,_⟩)
      · rw [Nat.mul_assoc] at r; omega
      · omega
  · omega

def vJ (s : Nat) := 10498807266+14495514624*s
def AJ (s : Nat) := 6488063+8957952*s
def BJ (s : Nat) := 43794425+60466176*s

theorem jLeftX (s : Nat) : Path (X (j (741+1024*s))) 1 (AJ s) 1 1 "O" := by
  have hp : Path 4325375 1 6488063 1 1 "O" := by unfold Path; decide +kernel
  have h := liftAffine (da:=5971968) (db:=8957952) (z:=2985984)
    hp (by decide) (by decide) s
  rw [show X (j (741+1024*s)) = 4325375+5971968*s by unfold X j; omega,
      show AJ s = 6488063+8957952*s by rfl]
  exact h

theorem jRightX (s : Nat) :
    Path (X (vJ s)) 17 (AJ s) 3 4936 "EEEOEEEEOEEEOEEEE" := by
  have hp : Path 31496421800 17 6488063 3 4936 "EEEOEEEEOEEEOEEEE" := by
    unfold Path; decide +kernel
  have h := liftAffine (da:=43486543872) (db:=8957952) (z:=331776)
    hp (by decide) (by decide) s
  rw [show X (vJ s) = 31496421800+43486543872*s by unfold X vJ; omega,
      show AJ s = 6488063+8957952*s by rfl]
  exact h

theorem jLeftY (s : Nat) : Path (Y (j (741+1024*s))) 3 (BJ s) 2 7 "OEO" := by
  have hp : Path 38928377 3 43794425 2 7 "OEO" := by unfold Path; decide +kernel
  have h := liftAffine (da:=53747712) (db:=60466176) (z:=6718464)
    hp (by decide) (by decide) s
  rw [show Y (j (741+1024*s)) = 38928377+53747712*s by unfold Y j; omega,
      show BJ s = 43794425+60466176*s by rfl]
  exact h

theorem jRightY (s : Nat) :
    Path (Y (vJ s)) 19 (BJ s) 4 2038 "EOEEEEOOEEOEEEEEEEE" := by
  have hp : Path 283467796202 19 43794425 4 2038 "EOEEEEOOEEOEEEEEEEE" := by
    unfold Path; decide +kernel
  have h := liftAffine (da:=391378894848) (db:=60466176) (z:=746496)
    hp (by decide) (by decide) s
  rw [show Y (vJ s) = 283467796202+391378894848*s by unfold Y vJ; omega,
      show BJ s = 43794425+60466176*s by rfl]
  exact h

theorem badJ (rem : Remaining0) (s : Nat) : Transfer (j (741+1024*s)) := by
  have pv : Transfer (vJ s) := evenTwo rem (by unfold vJ; omega)
    (by unfold vJ; omega)
  intro hx
  have ha0 := (converges_shift _ 1).mpr hx
  have ha : Converges (AJ s) := by rwa [(jLeftX s).1] at ha0
  have hv : Converges (X (vJ s)) :=
    (converges_shift _ 17).mp (by rwa [(jRightX s).1])
  have hb0 := (converges_shift _ 19).mpr (pv hv)
  have hb : Converges (BJ s) := by rwa [(jRightY s).1] at hb0
  exact (converges_shift _ 3).mp (by rwa [(jLeftY s).1])

theorem transferJ (rem : Remaining0) (t : Nat) : Transfer (j t) := by
  by_cases good : t%1024≠741
  · apply outside rem
    · exact ⟨0,j t+2,by decide,by unfold j; omega,by simp⟩
    · refine ⟨by unfold j; omega,fun d => good ((dyadic t).mp d),?_⟩
      unfold j
      rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
    · unfold j; omega
  · have eq : t=741+1024*(t/1024) := by omega
    rw [eq]
    exact badJ rem (t/1024)

private theorem oddThree (rem : Remaining0) {x : Nat} (h : x%4=3)
    (ter : ¬3 ∣ x+1) (reserve : ¬8192 ∣ x+1) : Transfer x := by
  apply outside rem
  · exact ⟨0,x+2,by decide,by omega,by simp⟩
  · refine ⟨ter,reserve,?_⟩
    rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
  · omega

private theorem oddFive (rem : Remaining0) {x : Nat} (h : x%32=5)
    (ter : ¬3 ∣ x+1) : Transfer x := by
  apply outside rem
  · exact ⟨0,x+2,by decide,by omega,by simp⟩
  · refine ⟨ter,by omega,?_⟩
    rintro (⟨a,_,_,e,_,_⟩ | ⟨a,k,d,e,r,_⟩)
    · omega
    · rw [Nat.mul_assoc] at r; omega
  · omega

private theorem doubleMeet {x v A B nx nv nyx nyv ox ov oyx oyv bx bv byx byv : Nat}
    {wx wv wyx wyv : String} (pv : Transfer v)
    (xx : Path (X x) nx A ox bx wx) (xv : Path (X v) nv A ov bv wv)
    (yx : Path (Y x) nyx B oyx byx wyx) (yv : Path (Y v) nyv B oyv byv wyv) :
    Transfer x := by
  intro hx
  have ha0 := (converges_shift _ nx).mpr hx
  have ha : Converges A := by rwa [xx.1] at ha0
  have hv : Converges (X v) := (converges_shift _ nv).mp (by rwa [xv.1])
  have hb0 := (converges_shift _ nyv).mpr (pv hv)
  have hb : Converges B := by rwa [yv.1] at hb0
  exact (converges_shift _ nyx).mp (by rwa [yx.1])

private theorem reverseMeet {x v B nx nyx nyv ox oyx oyv bx byx byv : Nat}
    {wx wyx wyv : String} (pv : Transfer v)
    (xx : Path (X v) nx (X x) ox bx wx)
    (yx : Path (Y x) nyx B oyx byx wyx)
    (yv : Path (Y v) nyv B oyv byv wyv) : Transfer x := by
  intro hx
  have hv : Converges (X v) := (converges_shift _ nx).mp (by rwa [xx.1])
  have hb0 := (converges_shift _ nyv).mpr (pv hv)
  have hb : Converges B := by rwa [yv.1] at hb0
  exact (converges_shift _ nyx).mp (by rwa [yx.1])

private theorem bridgeMeet {x v b ncut nbridge nback oc ob oback bc bb bback : Nat}
    {wcut wbridge wback : String} (pb : Transfer b) (pv : Transfer v)
    (cut : Path (X x) ncut (X b) oc bc wcut)
    (bridge : Path (X v) nbridge (Y b) ob bb wbridge)
    (back : Path (Y v) nback (Y x) oback bback wback) : Transfer x := by
  intro hx
  have xb0 := (converges_shift _ ncut).mpr hx
  have xb : Converges (X b) := by rwa [cut.1] at xb0
  have xv : Converges (X v) := (converges_shift _ nbridge).mp (by
    rw [bridge.1]
    exact pb xb)
  have yx0 := (converges_shift _ nback).mpr (pv xv)
  rwa [back.1] at yx0

def a1 (p : Nat) := 98+192*p
def v1 (p : Nat) := 32+64*p
def A1 (p : Nat) := 74+144*p
def B1 (p : Nat) := 125+243*p

theorem k1LeftX (p : Nat) : Path (X (a1 p)) 2 (A1 p) 0 0 "EE" := by
  have h0 : Path 296 2 74 0 0 "EE" := by unfold Path; decide +kernel
  have h := liftAffine (da:=576) (db:=144) (z:=144) h0 (by decide) (by decide) p
  rw [show X (a1 p)=296+576*p by unfold X a1; omega,
      show A1 p=74+144*p by rfl]
  exact h

theorem k1RightX (p : Nat) : Path (X (v1 p)) 2 (A1 p) 1 2 "EO" := by
  have h0 : Path 98 2 74 1 2 "EO" := by unfold Path; decide +kernel
  have h := liftAffine (da:=192) (db:=144) (z:=48) h0 (by decide) (by decide) p
  rw [show X (v1 p)=98+192*p by unfold X v1; omega,
      show A1 p=74+144*p by rfl]
  exact h

theorem k1LeftY (p : Nat) : Path (Y (a1 p)) 6 (B1 p) 1 2 "EOEEEE" := by
  have h0 : Path 2666 6 125 1 2 "EOEEEE" := by unfold Path; decide +kernel
  have h := liftAffine (da:=5184) (db:=243) (z:=81) h0 (by decide) (by decide) p
  rw [show Y (a1 p)=2666+5184*p by unfold Y a1; omega,
      show B1 p=125+243*p by rfl]
  exact h

theorem k1RightY (p : Nat) : Path (Y (v1 p)) 6 (B1 p) 2 44 "EEOEEO" := by
  have h0 : Path 884 6 125 2 44 "EEOEEO" := by unfold Path; decide +kernel
  have h := liftAffine (da:=1728) (db:=243) (z:=27) h0 (by decide) (by decide) p
  rw [show Y (v1 p)=884+1728*p by unfold Y v1; omega,
      show B1 p=125+243*p by rfl]
  exact h

theorem k1 (rem : Remaining0) (p : Nat) (good : p%3≠0) : Transfer (a1 p) := by
  have pv : Transfer (v1 p) := multipleEight rem (by unfold v1; omega)
    (by unfold v1; omega)
  exact doubleMeet pv (k1LeftX p) (k1RightX p) (k1LeftY p) (k1RightY p)

theorem k2 (rem : Remaining0) (p : Nat) (good : ¬27 ∣ CollatzResidualBase0T11.a p+1) :
    Transfer (CollatzResidualBase0T11.a p) := by
  have pb : Transfer (CollatzResidualBase0T11.b p) := multipleEight rem
    (by unfold CollatzResidualBase0T11.b; omega)
    (by unfold CollatzResidualBase0T11.b; omega)
  have pv : Transfer (CollatzResidualBase0T11.v p) := oddThree rem
    (by unfold CollatzResidualBase0T11.v; omega)
    (fun d => good ((CollatzResidualBase0T11.obstruction p).mp d))
    (by unfold CollatzResidualBase0T11.v; omega)
  exact bridgeMeet pb pv (CollatzResidualBase0T11.cut p)
    (CollatzResidualBase0T11.bridge p) (CollatzResidualBase0T11.back p)

theorem k4 (rem : Remaining0) (p : Nat) (good : ¬243 ∣ CollatzResidualBase0T56.a p+1) :
    Transfer (CollatzResidualBase0T56.a p) := by
  have pb : Transfer (CollatzResidualBase0T56.b p) := multipleEight rem
    (by unfold CollatzResidualBase0T56.b; omega)
    (by unfold CollatzResidualBase0T56.b; omega)
  have pv : Transfer (CollatzResidualBase0T56.v p) := oddThree rem
    (by unfold CollatzResidualBase0T56.v; omega)
    (fun d => good ((CollatzResidualBase0T56.obstruction p).mp d))
    (by unfold CollatzResidualBase0T56.v; omega)
  exact bridgeMeet pb pv (CollatzResidualBase0T56.cut p)
    (CollatzResidualBase0T56.bridge p) (CollatzResidualBase0T56.back p)

def v3 (q : Nat) := 3308743+33554432*q
def B3 (q : Nat) := 14133248+143327232*q

theorem k3X (q : Nat) : Path (X (v3 q)) 3 (X (c (2+27*q))) 3 19 "OOO" := by
  have h0 : Path 9926231 3 33501032 3 19 "OOO" := by unfold Path; decide +kernel
  have h := liftAffine (da:=100663296) (db:=339738624) (z:=12582912)
    h0 (by decide) (by decide) q
  rw [show X (v3 q)=9926231+100663296*q by unfold X v3; omega,
      show X (c (2+27*q))=33501032+339738624*q by unfold X c; omega]
  exact h

theorem k3Y (q : Nat) : Path (Y (c (2+27*q))) 6 (B3 q) 1 2 "EOEEEE" := by
  have h0 : Path 301509290 6 14133248 1 2 "EOEEEE" := by unfold Path; decide +kernel
  have h := liftAffine (da:=3057647616) (db:=143327232) (z:=47775744)
    h0 (by decide) (by decide) q
  rw [show Y (c (2+27*q))=301509290+3057647616*q by unfold Y c; omega,
      show B3 q=14133248+143327232*q by rfl]
  exact h

theorem k3V (q : Nat) : Path (Y (v3 q)) 9 (B3 q) 4 415 "OEOEEOEEO" := by
  have h0 : Path 89336081 9 14133248 4 415 "OEOEEOEEO" := by unfold Path; decide +kernel
  have h := liftAffine (da:=905969664) (db:=143327232) (z:=1769472)
    h0 (by decide) (by decide) q
  rw [show Y (v3 q)=89336081+905969664*q by unfold Y v3; omega,
      show B3 q=14133248+143327232*q by rfl]
  exact h

theorem k3 (rem : Remaining0) (q : Nat) (good : q%3≠2) :
    Transfer (c (2+27*q)) := by
  have pv : Transfer (v3 q) := oddThree rem (by unfold v3; omega)
    (by unfold v3; omega) (by unfold v3; omega)
  exact reverseMeet pv (k3X q) (k3Y q) (k3V q)

def v5 (q : Nat) := 120775199+134217728*q
def B5 (q : Nat) := 1160751104+1289945088*q

theorem k5X (q : Nat) : Path (X (v5 q)) 5 (X (c (218+243*q))) 5 211 "OOOOO" := by
  have h0 : Path 362325599 5 2751410024 5 211 "OOOOO" := by unfold Path; decide +kernel
  have h := liftAffine (da:=402653184) (db:=3057647616) (z:=12582912)
    h0 (by decide) (by decide) q
  rw [show X (v5 q)=362325599+402653184*q by unfold X v5; omega,
      show X (c (218+243*q))=2751410024+3057647616*q by unfold X c; omega]
  exact h

theorem k5Y (q : Nat) : Path (Y (c (218+243*q))) 6 (B5 q) 1 2 "EOEEEE" := by
  have h0 : Path 24762690218 6 1160751104 1 2 "EOEEEE" := by unfold Path; decide +kernel
  have h := liftAffine (da:=27518828544) (db:=1289945088) (z:=429981696)
    h0 (by decide) (by decide) q
  rw [show Y (c (218+243*q))=24762690218+27518828544*q by unfold Y c; omega,
      show B5 q=1160751104+1289945088*q by rfl]
  exact h

theorem k5V (q : Nat) : Path (Y (v5 q)) 11 (B5 q) 6 4495 "OEOOEEEOEOO" := by
  have h0 : Path 3260930393 11 1160751104 6 4495 "OEOOEEEOEOO" := by
    unfold Path; decide +kernel
  have h := liftAffine (da:=3623878656) (db:=1289945088) (z:=1769472)
    h0 (by decide) (by decide) q
  rw [show Y (v5 q)=3260930393+3623878656*q by unfold Y v5; omega,
      show B5 q=1160751104+1289945088*q by rfl]
  exact h

theorem k5 (rem : Remaining0) (q : Nat) (good : q%3≠0) :
    Transfer (c (218+243*q)) := by
  have pv : Transfer (v5 q) := oddThree rem (by unfold v5; omega)
    (by unfold v5; omega) (by unfold v5; omega)
  exact reverseMeet pv (k5X q) (k5Y q) (k5V q)

def v6 (q : Nat) := 80516799+268435456*q
def B6 (q : Nat) := 290187776+967458816*q

theorem k6X (q : Nat) : Path (X (v6 q)) 6 (X (c (218+729*q))) 6 665 "OOOOOO" := by
  have h0 : Path 241550399 6 2751410024 6 665 "OOOOOO" := by unfold Path; decide +kernel
  have h := liftAffine (da:=805306368) (db:=9172942848) (z:=12582912)
    h0 (by decide) (by decide) q
  rw [show X (v6 q)=241550399+805306368*q by unfold X v6; omega,
      show X (c (218+729*q))=2751410024+9172942848*q by unfold X c; omega]
  exact h

theorem k6Y (q : Nat) : Path (Y (c (218+729*q))) 8 (B6 q) 1 2 "EOEEEEEE" := by
  have h0 : Path 24762690218 8 290187776 1 2 "EOEEEEEE" := by unfold Path; decide +kernel
  have h := liftAffine (da:=82556485632) (db:=967458816) (z:=322486272)
    h0 (by decide) (by decide) q
  rw [show Y (c (218+729*q))=24762690218+82556485632*q by unfold Y c; omega,
      show B6 q=290187776+967458816*q by rfl]
  exact h

theorem k6V (q : Nat) :
    Path (Y (v6 q)) 14 (B6 q) 7 14093 "OEOOEOEOEOEEEO" := by
  have h0 : Path 2173953593 14 290187776 7 14093 "OEOOEOEOEOEEEO" := by
    unfold Path; decide +kernel
  have h := liftAffine (da:=7247757312) (db:=967458816) (z:=442368)
    h0 (by decide) (by decide) q
  rw [show Y (v6 q)=2173953593+7247757312*q by unfold Y v6; omega,
      show B6 q=290187776+967458816*q by rfl]
  exact h

theorem k6 (rem : Remaining0) (q : Nat) (good : q%3≠2) :
    Transfer (c (218+729*q)) := by
  have mod3 : (v6 q+1)%3=(q+1)%3 := by
    unfold v6
    simp [Nat.add_mod, Nat.mul_mod]
  have ter : ¬3 ∣ v6 q+1 := by
    intro d
    have hd := Nat.dvd_iff_mod_eq_zero.mp d
    rw [mod3] at hd
    omega
  have pv : Transfer (v6 q) := oddThree rem (by unfold v6; omega)
    ter (by unfold v6; omega)
  exact reverseMeet pv (k6X q) (k6Y q) (k6V q)

def v7 (q : Nat) := 237076881381+309237645312*q
def B7 (q : Nat) := 8900421632+11609505792*q

theorem k7X (q : Nat) :
    Path (X (v7 q)) 13 (X (c (1676+2187*q))) 5 11005 "OEOEEEOEEEEOO" := by
  have h0 : Path 711230644145 13 21097295720 5 11005 "OEOEEEOEEEEOO" := by
    unfold Path; decide +kernel
  have h := liftAffine (da:=927712935936) (db:=27518828544) (z:=113246208)
    h0 (by decide) (by decide) q
  rw [show X (v7 q)=711230644145+927712935936*q by unfold X v7; omega,
      show X (c (1676+2187*q))=21097295720+27518828544*q by unfold X c; omega]
  exact h

theorem k7Y (q : Nat) : Path (Y (c (1676+2187*q))) 6 (B7 q) 1 2 "EOEEEE" := by
  have h0 : Path 189875661482 6 8900421632 1 2 "EOEEEE" := by unfold Path; decide +kernel
  have h := liftAffine (da:=247669456896) (db:=11609505792) (z:=3869835264)
    h0 (by decide) (by decide) q
  rw [show Y (c (1676+2187*q))=189875661482+247669456896*q by unfold Y c; omega,
      show B7 q=8900421632+11609505792*q by rfl]
  exact h

theorem k7V (q : Nat) :
    Path (Y (v7 q)) 19 (B7 q) 6 361213 "OOEOOEEEEEEEEEEOEEO" := by
  have h0 : Path 6401075797307 19 8900421632 6 361213 "OOEOOEEEEEEEEEEOEEO" := by
    unfold Path; decide +kernel
  have h := liftAffine (da:=8349416423424) (db:=11609505792) (z:=15925248)
    h0 (by decide) (by decide) q
  rw [show Y (v7 q)=6401075797307+8349416423424*q by unfold Y v7; omega,
      show B7 q=8900421632+11609505792*q by rfl]
  exact h

theorem k7 (rem : Remaining0) (q : Nat) : Transfer (c (1676+2187*q)) := by
  have mod3 : (v7 q+1)%3=1 := by
    unfold v7
    simp [Nat.add_mod, Nat.mul_mod]
  have ter : ¬3 ∣ v7 q+1 := by
    intro d
    have hd := Nat.dvd_iff_mod_eq_zero.mp d
    omega
  have pv : Transfer (v7 q) := oddFive rem (by unfold v7; omega) ter
  exact reverseMeet pv (k7X q) (k7Y q) (k7V q)

private theorem c3 (t : Nat) : 3 ∣ c t+1 ↔ t%3=2 := by unfold c; omega
private theorem c27 (t : Nat) : 27 ∣ c t+1 ↔ t%27=2 := by unfold c; omega
private theorem c243 (t : Nat) : 243 ∣ c t+1 ↔ t%243=218 := by unfold c; omega

private theorem case1 (rem : Remaining0) (t : Nat) (h3 : t%3=2)
    (h9 : t%9≠2) : Transfer (c t) := by
  let q := t/3
  let p := 58161+65536*q
  have eq : t=2+3*q := by dsimp [q]; omega
  have qgood : q%3≠0 := by dsimp [q]; omega
  have good : p%3≠0 := by dsimp [p]; omega
  have xeq : c t=a1 p := by
    rw [eq]
    dsimp [p]
    unfold c a1
    omega
  rw [xeq]
  exact k1 rem p good

private theorem case2 (rem : Remaining0) (t : Nat) (h9 : t%9=2)
    (h27 : t%27≠2) : Transfer (c t) := by
  let q := t/9
  let p := 38774+131072*q
  have eq : t=2+9*q := by dsimp [q]; omega
  have xeq : c t=CollatzResidualBase0T11.a p := by
    rw [eq]
    dsimp [p]
    unfold c CollatzResidualBase0T11.a
    omega
  have good : ¬27 ∣ CollatzResidualBase0T11.a p+1 := by
    rw [← xeq]
    exact fun d => h27 ((c27 t).mp d)
  rw [xeq]
  exact k2 rem p good

private theorem case3 (rem : Remaining0) (t : Nat) (h27 : t%27=2)
    (h81 : t%81≠56) : Transfer (c t) := by
  have eq : t=2+27*(t/27) := by omega
  have good : (t/27)%3≠2 := by omega
  rw [eq]
  exact k3 rem (t/27) good

private theorem case4 (rem : Remaining0) (t : Nat) (h81 : t%81=56)
    (h243 : t%243≠218) : Transfer (c t) := by
  let q := t/81
  let p := 91689+131072*q
  have eq : t=56+81*q := by dsimp [q]; omega
  have xeq : c t=CollatzResidualBase0T56.a p := by
    rw [eq]
    dsimp [p]
    unfold c CollatzResidualBase0T56.a
    omega
  have good : ¬243 ∣ CollatzResidualBase0T56.a p+1 := by
    rw [← xeq]
    exact fun d => h243 ((c243 t).mp d)
  rw [xeq]
  exact k4 rem p good

private theorem case5 (rem : Remaining0) (t : Nat) (h243 : t%243=218)
    (h729 : t%729≠218) : Transfer (c t) := by
  have eq : t=218+243*(t/243) := by omega
  have good : (t/243)%3≠0 := by omega
  rw [eq]
  exact k5 rem (t/243) good

private theorem case6 (rem : Remaining0) (t : Nat) (h729 : t%729=218)
    (h2187 : t%2187≠1676) : Transfer (c t) := by
  have eq : t=218+729*(t/729) := by omega
  have good : (t/729)%3≠2 := by omega
  rw [eq]
  exact k6 rem (t/729) good

private theorem case7 (rem : Remaining0) (t : Nat) (h2187 : t%2187=1676) :
    Transfer (c t) := by
  have eq : t=1676+2187*(t/2187) := by omega
  rw [eq]
  exact k7 rem (t/2187)

theorem transferC (rem : Remaining0) (t : Nat) : Transfer (c t) := by
  by_cases h3 : t%3=2
  · by_cases h9 : t%9=2
    · by_cases h27 : t%27=2
      · by_cases h81 : t%81=56
        · by_cases h243 : t%243=218
          · by_cases h729 : t%729=218
            · by_cases h2187 : t%2187=1676
              · exact case7 rem t h2187
              · exact case6 rem t h729 h2187
            · exact case5 rem t h243 h729
          · exact case4 rem t h81 h243
        · exact case3 rem t h27 h81
      · exact case2 rem t h9 h27
    · exact case1 rem t h3 h9
  · exact evenTwo rem (by unfold c; omega) (fun d => h3 ((c3 t).mp d))

private theorem transferI (rem : Remaining0) (t : Nat) : Transfer (i t) := by
  apply outside rem
  · exact ⟨2,(i t+2)/4,by decide,by unfold i; omega,by unfold i; omega⟩
  · refine ⟨by unfold i; omega,by unfold i; omega,?_⟩
    unfold i
    rintro (⟨a,_,_,e,_,_⟩ | ⟨a,_,_,e,_,_⟩) <;> omega
  · unfold i; omega

theorem transfer (rem : Remaining0) (t : Nat) : Transfer (u t) := by
  have pi := transferI rem t
  have pj := transferJ rem t
  have pc := transferC rem t
  intro hx
  have xi : Converges (X (i t)) :=
    (converges_shift _ 2).mp (by rwa [(start t).1])
  have xj := (converges_shift _ 7).mpr (pi xi)
  rw [(between t).1] at xj
  have hk := (converges_shift _ 3).mpr (pj xj)
  rw [(left t).1] at hk
  have xc : Converges (X (c t)) :=
    (converges_shift _ 22).mp (by rwa [(right t).1])
  have hy := (converges_shift _ 14).mpr (pc xc)
  rwa [(finish t).1] at hy

theorem mixed (rem : Remaining0) : Transfer (u 1775333) := transfer rem 1775333

theorem mixed_facts : 1775333%1024=741 ∧ 1775333%2187=1676 ∧
    6561 ∣ c 1775333+1 ∧ ¬19683 ∣ c 1775333+1 := by
  unfold c
  decide +kernel

theorem remaining_iff : CollatzResidualBase0T68.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old x low el free
    exact old x low el (fun h => free (Or.inl h))
  · intro rem x low el old
    by_cases h : Added x
    · obtain ⟨t,rfl⟩ := h
      exact transfer rem t
    · exact rem x low el (fun r => r.elim old h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔
      (Remaining0 ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0T68.convergence_iff_remaining.trans
    (and_congr remaining_iff Iff.rfl)

end CollatzResidualBase0W768Complete
