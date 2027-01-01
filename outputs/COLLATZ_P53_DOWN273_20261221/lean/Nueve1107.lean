import GapSkewFast103
import Entrada545875Between
namespace Nueve1107
open CollatzCharacterBridge.CoberturaInverted

/-- Physical route s=4, r=3; all leaves paid from the same origin. -/
theorem route_4_3 (t : Nat)
    (ih : Salida545875.Restricted (44868622104722261169235+64621732218373901647872*t)) :
    Transfer (44868622104722261169235+64621732218373901647872*t) := by
  have hb0 : Transfer (133244462683549354963+191904444202025484288*t) :=
    GapSkewFast103.paid 44868622104722261169235 64621732218373901647872 133244462683549354963 191904444202025484288 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (7026563461827798015+10119960924716187648*t) :=
    GapSkewFast103.paid 44868622104722261169235 64621732218373901647872 7026563461827798015 10119960924716187648 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (6395734208810369038058+9211413321697223245824*t) → Converges (X (133244462683549354963+191904444202025484288*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨6395734208810369038058,9211413321697223245824⟩) 26 (Phase85Unweighted.xp ⟨133244462683549354963,191904444202025484288⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (133244462683549354963+191904444202025484288*t)) → Converges (X (7026563461827798015+10119960924716187648*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨133244462683549354963,191904444202025484288⟩) 9 (Phase85Unweighted.xp ⟨7026563461827798015,10119960924716187648⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (7026563461827798015+10119960924716187648*t)) → Converges (78959681590251469607+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨7026563461827798015,10119960924716187648⟩) 0 (⟨78959681590251469607,113721152119718805504⟩) 13
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (6395734208810369038058+9211413321697223245824*t) → Converges (78959681590251469607+113721152119718805504*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 93191010+134217728*t
  have hA : 178863074726995+481469424205824*v = 44868622104722261169235+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 6395734208810369038058+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 78959681590251469607+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=4, r=26; all leaves paid from the same origin. -/
theorem route_4_26 (t : Nat)
    (ih : Salida545875.Restricted (73589391979555106346067+193865196655121704943616*t)) :
    Transfer (73589391979555106346067+193865196655121704943616*t) := by
  have hb0 : Transfer (218535326773338459091+575713332606076452864*t) :=
    GapSkewFast103.paid 73589391979555106346067 193865196655121704943616 218535326773338459091 575713332606076452864 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (11524323872812770303+30359882774148562944*t) :=
    GapSkewFast103.paid 73589391979555106346067 193865196655121704943616 11524323872812770303 30359882774148562944 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (10489695685120246036202+27634239965091669737472*t) → Converges (X (218535326773338459091+575713332606076452864*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨10489695685120246036202,27634239965091669737472⟩) 26 (Phase85Unweighted.xp ⟨218535326773338459091,575713332606076452864⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (218535326773338459091+575713332606076452864*t)) → Converges (X (11524323872812770303+30359882774148562944*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨218535326773338459091,575713332606076452864⟩) 9 (Phase85Unweighted.xp ⟨11524323872812770303,30359882774148562944⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (11524323872812770303+30359882774148562944*t)) → Converges (129502415865682049831+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨11524323872812770303,30359882774148562944⟩) 0 (⟨129502415865682049831,341163456359156416512⟩) 13
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (10489695685120246036202+27634239965091669737472*t) → Converges (129502415865682049831+341163456359156416512*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 50947777+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 73589391979555106346067+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 10489695685120246036202+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 129502415865682049831+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=4, r=60; all leaves paid from the same origin. -/
theorem route_4_60 (t : Nat)
    (ih : Salida545875.Restricted (23328044698597627286611+581595589965365114830848*t)) :
    Transfer (23328044698597627286611+581595589965365114830848*t) := by
  have hb0 : Transfer (69276314616207526867+1727139997818229358592*t) :=
    GapSkewFast103.paid 23328044698597627286611 581595589965365114830848 69276314616207526867 1727139997818229358592 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (3653243153589068799+91079648322445688832*t) :=
    GapSkewFast103.paid 23328044698597627286611 581595589965365114830848 3653243153589068799 91079648322445688832 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (3325263101577961289450+82902719895275009212416*t) → Converges (X (69276314616207526867+1727139997818229358592*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨3325263101577961289450,82902719895275009212416⟩) 26 (Phase85Unweighted.xp ⟨69276314616207526867,1727139997818229358592⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (69276314616207526867+1727139997818229358592*t)) → Converges (X (3653243153589068799+91079648322445688832*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨69276314616207526867,1727139997818229358592⟩) 9 (Phase85Unweighted.xp ⟨3653243153589068799,91079648322445688832⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (3653243153589068799+91079648322445688832*t)) → Converges (41052630883678534439+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨3653243153589068799,91079648322445688832⟩) 0 (⟨41052630883678534439,1023490369077469249536⟩) 13
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (3325263101577961289450+82902719895275009212416*t) → Converges (41052630883678534439+1023490369077469249536*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 5383529+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 23328044698597627286611+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 3325263101577961289450+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 41052630883678534439+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=8, r=3; all leaves paid from the same origin. -/
theorem route_8_3 (t : Nat)
    (ih : Salida545875.Restricted (24674330786480416904275+64621732218373901647872*t)) :
    Transfer (24674330786480416904275+64621732218373901647872*t) := by
  have hb0 : Transfer (30912605382831915003+80959687397729501184*t) :=
    GapSkewFast103.paid 24674330786480416904275 64621732218373901647872 30912605382831915003 80959687397729501184 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (938970388503519418341+2459150504706033598464*t) :=
    GapSkewFast103.paid 24674330786480416904275 64621732218373901647872 938970388503519418341 2459150504706033598464 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (117371298562939927291+307393813088254199808*t) :=
    GapSkewFast103.paid 24674330786480416904275 64621732218373901647872 117371298562939927291 307393813088254199808 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (3517167545779986773738+9211413321697223245824*t) → Converges (X (30912605382831915003+80959687397729501184*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨3517167545779986773738,9211413321697223245824⟩) 10 (Phase85Unweighted.xp ⟨30912605382831915003,80959687397729501184⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (30912605382831915003+80959687397729501184*t)) → Converges (X (938970388503519418341+2459150504706033598464*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨30912605382831915003,80959687397729501184⟩) 14 (Phase85Unweighted.xp ⟨938970388503519418341,2459150504706033598464⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (938970388503519418341+2459150504706033598464*t)) → Converges (X (117371298562939927291+307393813088254199808*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨938970388503519418341,2459150504706033598464⟩) 14 (Phase85Unweighted.xp ⟨117371298562939927291,307393813088254199808⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (117371298562939927291+307393813088254199808*t)) → Converges (43421821552839342887+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨117371298562939927291,307393813088254199808⟩) 11 (⟨43421821552839342887,113721152119718805504⟩) 27
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (3517167545779986773738+9211413321697223245824*t) → Converges (43421821552839342887+113721152119718805504*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 51247970+134217728*t
  have hA : 178863074726995+481469424205824*v = 24674330786480416904275+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 3517167545779986773738+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 43421821552839342887+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=8, r=26; all leaves paid from the same origin. -/
theorem route_8_26 (t : Nat)
    (ih : Salida545875.Restricted (182638565098061065376851+193865196655121704943616*t)) :
    Transfer (182638565098061065376851+193865196655121704943616*t) := by
  have hb0 : Transfer (228814063466170695675+242879062193188503552*t) :=
    GapSkewFast103.paid 182638565098061065376851 193865196655121704943616 228814063466170695675 242879062193188503552 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (6950227177784934881253+7377451514118100795392*t) :=
    GapSkewFast103.paid 182638565098061065376851 193865196655121704943616 6950227177784934881253 7377451514118100795392 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (868778397223116860155+922181439264762599424*t) :=
    GapSkewFast103.paid 182638565098061065376851 193865196655121704943616 868778397223116860155 922181439264762599424 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (26033955665484310263530+27634239965091669737472*t) → Converges (X (228814063466170695675+242879062193188503552*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨26033955665484310263530,27634239965091669737472⟩) 10 (Phase85Unweighted.xp ⟨228814063466170695675,242879062193188503552⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (228814063466170695675+242879062193188503552*t)) → Converges (X (6950227177784934881253+7377451514118100795392*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨228814063466170695675,242879062193188503552⟩) 14 (Phase85Unweighted.xp ⟨6950227177784934881253,7377451514118100795392⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (6950227177784934881253+7377451514118100795392*t)) → Converges (X (868778397223116860155+922181439264762599424*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨6950227177784934881253,7377451514118100795392⟩) 14 (Phase85Unweighted.xp ⟨868778397223116860155,922181439264762599424⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (868778397223116860155+922181439264762599424*t)) → Converges (321406860067707534119+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨868778397223116860155,922181439264762599424⟩) 11 (⟨321406860067707534119,341163456359156416512⟩) 27
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (26033955665484310263530+27634239965091669737472*t) → Converges (321406860067707534119+341163456359156416512*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 126445249+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 182638565098061065376851+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 26033955665484310263530+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 321406860067707534119+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=8, r=60; all leaves paid from the same origin. -/
theorem route_8_60 (t : Nat)
    (ih : Salida545875.Restricted (132377217817103586317395+581595589965365114830848*t)) :
    Transfer (132377217817103586317395+581595589965365114830848*t) := by
  have hb0 : Transfer (165845417712381083643+728637186579565510656*t) :=
    GapSkewFast103.paid 132377217817103586317395 581595589965365114830848 165845417712381083643 728637186579565510656 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (5037554563013575415781+22132354542354302386176*t) :=
    GapSkewFast103.paid 132377217817103586317395 581595589965365114830848 5037554563013575415781 22132354542354302386176 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (629694320376696926971+2766544317794287798272*t) :=
    GapSkewFast103.paid 132377217817103586317395 581595589965365114830848 629694320376696926971 2766544317794287798272 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (18869523081942025516778+82902719895275009212416*t) → Converges (X (165845417712381083643+728637186579565510656*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨18869523081942025516778,82902719895275009212416⟩) 10 (Phase85Unweighted.xp ⟨165845417712381083643,728637186579565510656⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (165845417712381083643+728637186579565510656*t)) → Converges (X (5037554563013575415781+22132354542354302386176*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨165845417712381083643,728637186579565510656⟩) 14 (Phase85Unweighted.xp ⟨5037554563013575415781,22132354542354302386176⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (5037554563013575415781+22132354542354302386176*t)) → Converges (X (629694320376696926971+2766544317794287798272*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨5037554563013575415781,22132354542354302386176⟩) 14 (Phase85Unweighted.xp ⟨629694320376696926971,2766544317794287798272⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (629694320376696926971+2766544317794287798272*t)) → Converges (232957075085704018727+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨629694320376696926971,2766544317794287798272⟩) 11 (⟨232957075085704018727,1023490369077469249536⟩) 27
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (18869523081942025516778+82902719895275009212416*t) → Converges (232957075085704018727+1023490369077469249536*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 30549353+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 132377217817103586317395+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 18869523081942025516778+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 232957075085704018727+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=24, r=3; all leaves paid from the same origin. -/
theorem route_24_3 (t : Nat)
    (ih : Salida545875.Restricted (8518897731886941492307+64621732218373901647872*t)) :
    Transfer (8518897731886941492307+64621732218373901647872*t) := by
  have hb0 : Transfer (12006768975074482171+91079648322445688832*t) :=
    GapSkewFast103.paid 8518897731886941492307 64621732218373901647872 12006768975074482171 91079648322445688832 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (144081227700893786085+1092955779869348265984*t) :=
    GapSkewFast103.paid 8518897731886941492307 64621732218373901647872 144081227700893786085 1092955779869348265984 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (128072202400794476523+971516248772754014208*t) :=
    GapSkewFast103.paid 8518897731886941492307 64621732218373901647872 128072202400794476523 971516248772754014208 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (1214314215355680962282+9211413321697223245824*t) → Converges (X (12006768975074482171+91079648322445688832*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨1214314215355680962282,9211413321697223245824⟩) 17 (Phase85Unweighted.xp ⟨12006768975074482171,91079648322445688832⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (12006768975074482171+91079648322445688832*t)) → Converges (X (144081227700893786085+1092955779869348265984*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨12006768975074482171,91079648322445688832⟩) 13 (Phase85Unweighted.xp ⟨144081227700893786085,1092955779869348265984⟩) 15
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (144081227700893786085+1092955779869348265984*t)) → Converges (X (128072202400794476523+971516248772754014208*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨144081227700893786085,1092955779869348265984⟩) 16 (Phase85Unweighted.xp ⟨128072202400794476523,971516248772754014208⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (128072202400794476523+971516248772754014208*t)) → Converges (14991533522909641511+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨128072202400794476523,971516248772754014208⟩) 17 (⟨14991533522909641511,113721152119718805504⟩) 25
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (1214314215355680962282+9211413321697223245824*t) → Converges (14991533522909641511+113721152119718805504*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 17693538+134217728*t
  have hA : 178863074726995+481469424205824*v = 8518897731886941492307+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 1214314215355680962282+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 14991533522909641511+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=24, r=26; all leaves paid from the same origin. -/
theorem route_24_26 (t : Nat)
    (ih : Salida545875.Restricted (37239667606719786669139+193865196655121704943616*t)) :
    Transfer (37239667606719786669139+193865196655121704943616*t) := by
  have hb0 : Transfer (52486612673939232763+273238944967337066496*t) :=
    GapSkewFast103.paid 37239667606719786669139 193865196655121704943616 52486612673939232763 273238944967337066496 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (629839352087270793189+3278867339608044797952*t) :=
    GapSkewFast103.paid 37239667606719786669139 193865196655121704943616 629839352087270793189 3278867339608044797952 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (559857201855351816171+2914548746318262042624*t) :=
    GapSkewFast103.paid 37239667606719786669139 193865196655121704943616 559857201855351816171 2914548746318262042624 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (5308275691665557960426+27634239965091669737472*t) → Converges (X (52486612673939232763+273238944967337066496*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨5308275691665557960426,27634239965091669737472⟩) 17 (Phase85Unweighted.xp ⟨52486612673939232763,273238944967337066496⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (52486612673939232763+273238944967337066496*t)) → Converges (X (629839352087270793189+3278867339608044797952*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨52486612673939232763,273238944967337066496⟩) 13 (Phase85Unweighted.xp ⟨629839352087270793189,3278867339608044797952⟩) 15
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (629839352087270793189+3278867339608044797952*t)) → Converges (X (559857201855351816171+2914548746318262042624*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨629839352087270793189,3278867339608044797952⟩) 16 (Phase85Unweighted.xp ⟨559857201855351816171,2914548746318262042624⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (559857201855351816171+2914548746318262042624*t)) → Converges (65534267798340221735+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨559857201855351816171,2914548746318262042624⟩) 17 (⟨65534267798340221735,341163456359156416512⟩) 25
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (5308275691665557960426+27634239965091669737472*t) → Converges (65534267798340221735+341163456359156416512*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 25781953+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 37239667606719786669139+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 5308275691665557960426+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 65534267798340221735+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=24, r=60; all leaves paid from the same origin. -/
theorem route_24_60 (t : Nat)
    (ih : Salida545875.Restricted (568573910291127422440531+581595589965365114830848*t)) :
    Transfer (568573910291127422440531+581595589965365114830848*t) := by
  have hb0 : Transfer (801363721102937118715+819716834902011199488*t) :=
    GapSkewFast103.paid 568573910291127422440531 581595589965365114830848 801363721102937118715 819716834902011199488 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (9616364653235245424613+9836602018824134393856*t) :=
    GapSkewFast103.paid 568573910291127422440531 581595589965365114830848 9616364653235245424613 9836602018824134393856 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (8547879691764662599659+8743646238954786127872*t) :=
    GapSkewFast103.paid 568573910291127422440531 581595589965365114830848 8547879691764662599659 8743646238954786127872 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (81046563003398282426090+82902719895275009212416*t) → Converges (X (801363721102937118715+819716834902011199488*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨81046563003398282426090,82902719895275009212416⟩) 17 (Phase85Unweighted.xp ⟨801363721102937118715,819716834902011199488⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (801363721102937118715+819716834902011199488*t)) → Converges (X (9616364653235245424613+9836602018824134393856*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨801363721102937118715,819716834902011199488⟩) 13 (Phase85Unweighted.xp ⟨9616364653235245424613,9836602018824134393856⟩) 15
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (9616364653235245424613+9836602018824134393856*t)) → Converges (X (8547879691764662599659+8743646238954786127872*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨9616364653235245424613,9836602018824134393856⟩) 16 (Phase85Unweighted.xp ⟨8547879691764662599659,8743646238954786127872⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (8547879691764662599659+8743646238954786127872*t)) → Converges (1000574851893805955879+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨8547879691764662599659,8743646238954786127872⟩) 17 (⟨1000574851893805955879,1023490369077469249536⟩) 25
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (81046563003398282426090+82902719895275009212416*t) → Converges (1000574851893805955879+1023490369077469249536*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 131212649+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 568573910291127422440531+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 81046563003398282426090+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 1000574851893805955879+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=28, r=3; all leaves paid from the same origin. -/
theorem route_28_3 (t : Nat)
    (ih : Salida545875.Restricted (52946338632018998875219+64621732218373901647872*t)) :
    Transfer (52946338632018998875219+64621732218373901647872*t) := by
  have hb0 : Transfer (66332468619338571771+80959687397729501184*t) :=
    GapSkewFast103.paid 52946338632018998875219 64621732218373901647872 66332468619338571771 80959687397729501184 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (1343232489541606078437+1639433669804022398976*t) :=
    GapSkewFast103.paid 52946338632018998875219 64621732218373901647872 1343232489541606078437 1639433669804022398976 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (1061319497909417148393+1295354998363672018944*t) :=
    GapSkewFast103.paid 52946338632018998875219 64621732218373901647872 1061319497909417148393 1295354998363672018944 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (7547160874022521943786+9211413321697223245824*t) → Converges (X (66332468619338571771+80959687397729501184*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨7547160874022521943786,9211413321697223245824⟩) 10 (Phase85Unweighted.xp ⟨66332468619338571771,80959687397729501184⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (66332468619338571771+80959687397729501184*t)) → Converges (X (1343232489541606078437+1639433669804022398976*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨66332468619338571771,80959687397729501184⟩) 13 (Phase85Unweighted.xp ⟨1343232489541606078437,1639433669804022398976⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (1343232489541606078437+1639433669804022398976*t)) → Converges (X (1061319497909417148393+1295354998363672018944*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1343232489541606078437,1639433669804022398976⟩) 14 (Phase85Unweighted.xp ⟨1061319497909417148393,1295354998363672018944⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (1061319497909417148393+1295354998363672018944*t)) → Converges (93174825605216320295+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1061319497909417148393,1295354998363672018944⟩) 17 (⟨93174825605216320295,113721152119718805504⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (7547160874022521943786+9211413321697223245824*t) → Converges (93174825605216320295+113721152119718805504*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 109968226+134217728*t
  have hA : 178863074726995+481469424205824*v = 52946338632018998875219+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 7547160874022521943786+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 93174825605216320295+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=28, r=26; all leaves paid from the same origin. -/
theorem route_28_26 (t : Nat)
    (ih : Salida545875.Restricted (146288840725225745699923+193865196655121704943616*t)) :
    Transfer (146288840725225745699923+193865196655121704943616*t) := by
  have hb0 : Transfer (183274239304947851259+242879062193188503552*t) :=
    GapSkewFast103.paid 146288840725225745699923 193865196655121704943616 183274239304947851259 242879062193188503552 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (3711303345925193988069+4918301009412067196928*t) :=
    GapSkewFast103.paid 146288840725225745699923 193865196655121704943616 3711303345925193988069 4918301009412067196928 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (2932387828879165620201+3886064995091016056832*t) :=
    GapSkewFast103.paid 146288840725225745699923 193865196655121704943616 2932387828879165620201 3886064995091016056832 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (20852535672029622187754+27634239965091669737472*t) → Converges (X (183274239304947851259+242879062193188503552*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨20852535672029622187754,27634239965091669737472⟩) 10 (Phase85Unweighted.xp ⟨183274239304947851259,242879062193188503552⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (183274239304947851259+242879062193188503552*t)) → Converges (X (3711303345925193988069+4918301009412067196928*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨183274239304947851259,242879062193188503552⟩) 13 (Phase85Unweighted.xp ⟨3711303345925193988069,4918301009412067196928⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (3711303345925193988069+4918301009412067196928*t)) → Converges (X (2932387828879165620201+3886064995091016056832*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨3711303345925193988069,4918301009412067196928⟩) 14 (Phase85Unweighted.xp ⟨2932387828879165620201,3886064995091016056832⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (2932387828879165620201+3886064995091016056832*t)) → Converges (257438712000365706023+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨2932387828879165620201,3886064995091016056832⟩) 17 (⟨257438712000365706023,341163456359156416512⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (20852535672029622187754+27634239965091669737472*t) → Converges (257438712000365706023+341163456359156416512*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 101279425+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 146288840725225745699923+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 20852535672029622187754+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 257438712000365706023+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=28, r=60; all leaves paid from the same origin. -/
theorem route_28_60 (t : Nat)
    (ih : Salida545875.Restricted (96027493444268266640467+581595589965365114830848*t)) :
    Transfer (96027493444268266640467+581595589965365114830848*t) := by
  have hb0 : Transfer (120305593551158239227+728637186579565510656*t) :=
    GapSkewFast103.paid 96027493444268266640467 581595589965365114830848 120305593551158239227 728637186579565510656 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (2436188269410954344421+14754903028236201590784*t) :=
    GapSkewFast103.paid 96027493444268266640467 581595589965365114830848 2436188269410954344421 14754903028236201590784 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (1924889496818531827689+11658194985273048170496*t) :=
    GapSkewFast103.paid 96027493444268266640467 581595589965365114830848 1924889496818531827689 11658194985273048170496 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (13688103088487337441002+82902719895275009212416*t) → Converges (X (120305593551158239227+728637186579565510656*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨13688103088487337441002,82902719895275009212416⟩) 10 (Phase85Unweighted.xp ⟨120305593551158239227,728637186579565510656⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (120305593551158239227+728637186579565510656*t)) → Converges (X (2436188269410954344421+14754903028236201590784*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨120305593551158239227,728637186579565510656⟩) 13 (Phase85Unweighted.xp ⟨2436188269410954344421,14754903028236201590784⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (2436188269410954344421+14754903028236201590784*t)) → Converges (X (1924889496818531827689+11658194985273048170496*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨2436188269410954344421,14754903028236201590784⟩) 14 (Phase85Unweighted.xp ⟨1924889496818531827689,11658194985273048170496⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (1924889496818531827689+11658194985273048170496*t)) → Converges (168988927018362190631+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1924889496818531827689,11658194985273048170496⟩) 17 (⟨168988927018362190631,1023490369077469249536⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (13688103088487337441002+82902719895275009212416*t) → Converges (168988927018362190631+1023490369077469249536*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 22160745+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 96027493444268266640467+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 13688103088487337441002+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 168988927018362190631+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=36, r=3; all leaves paid from the same origin. -/
theorem route_36_3 (t : Nat)
    (ih : Salida545875.Restricted (12557755995535310345299+64621732218373901647872*t)) :
    Transfer (12557755995535310345299+64621732218373901647872*t) := by
  have hb0 : Transfer (37292240582536612819+191904444202025484288*t) :=
    GapSkewFast103.paid 12557755995535310345299 64621732218373901647872 37292240582536612819 191904444202025484288 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (1966582999469704191+10119960924716187648*t) :=
    GapSkewFast103.paid 12557755995535310345299 64621732218373901647872 1966582999469704191 10119960924716187648 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (1790027547961757415146+9211413321697223245824*t) → Converges (X (37292240582536612819+191904444202025484288*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨1790027547961757415146,9211413321697223245824⟩) 26 (Phase85Unweighted.xp ⟨37292240582536612819,191904444202025484288⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (37292240582536612819+191904444202025484288*t)) → Converges (X (1966582999469704191+10119960924716187648*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨37292240582536612819,191904444202025484288⟩) 9 (Phase85Unweighted.xp ⟨1966582999469704191,10119960924716187648⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (1966582999469704191+10119960924716187648*t)) → Converges (22099105530392066855+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1966582999469704191,10119960924716187648⟩) 0 (⟨22099105530392066855,113721152119718805504⟩) 13
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (1790027547961757415146+9211413321697223245824*t) → Converges (22099105530392066855+113721152119718805504*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 26082146+134217728*t
  have hA : 178863074726995+481469424205824*v = 12557755995535310345299+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 1790027547961757415146+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 22099105530392066855+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=36, r=26; all leaves paid from the same origin. -/
theorem route_36_26 (t : Nat)
    (ih : Salida545875.Restricted (170521990307115958817875+193865196655121704943616*t)) :
    Transfer (170521990307115958817875+193865196655121704943616*t) := by
  have hb0 : Transfer (506391993076376685523+575713332606076452864*t) :=
    GapSkewFast103.paid 170521990307115958817875 193865196655121704943616 506391993076376685523 575713332606076452864 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (26704265259887051775+30359882774148562944*t) :=
    GapSkewFast103.paid 170521990307115958817875 193865196655121704943616 26704265259887051775 30359882774148562944 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (24306815667666080904938+27634239965091669737472*t) → Converges (X (506391993076376685523+575713332606076452864*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨24306815667666080904938,27634239965091669737472⟩) 26 (Phase85Unweighted.xp ⟨506391993076376685523,575713332606076452864⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (506391993076376685523+575713332606076452864*t)) → Converges (X (26704265259887051775+30359882774148562944*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨506391993076376685523,575713332606076452864⟩) 9 (Phase85Unweighted.xp ⟨26704265259887051775,30359882774148562944⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (26704265259887051775+30359882774148562944*t)) → Converges (300084144045260258087+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨26704265259887051775,30359882774148562944⟩) 0 (⟨300084144045260258087,341163456359156416512⟩) 13
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (24306815667666080904938+27634239965091669737472*t) → Converges (300084144045260258087+341163456359156416512*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 118056641+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 170521990307115958817875+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 24306815667666080904938+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 300084144045260258087+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=36, r=60; all leaves paid from the same origin. -/
theorem route_36_60 (t : Nat)
    (ih : Salida545875.Restricted (314125839681280184702035+581595589965365114830848*t)) :
    Transfer (314125839681280184702035+581595589965365114830848*t) := by
  have hb0 : Transfer (932846313525322206163+1727139997818229358592*t) :=
    GapSkewFast103.paid 314125839681280184702035 581595589965365114830848 932846313525322206163 1727139997818229358592 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (49193067314811913215+91079648322445688832*t) :=
    GapSkewFast103.paid 314125839681280184702035 581595589965365114830848 49193067314811913215 91079648322445688832 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (44776623049215465895658+82902719895275009212416*t) → Converges (X (932846313525322206163+1727139997818229358592*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨44776623049215465895658,82902719895275009212416⟩) 26 (Phase85Unweighted.xp ⟨932846313525322206163,1727139997818229358592⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (932846313525322206163+1727139997818229358592*t)) → Converges (X (49193067314811913215+91079648322445688832*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨932846313525322206163,1727139997818229358592⟩) 9 (Phase85Unweighted.xp ⟨49193067314811913215,91079648322445688832⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (49193067314811913215+91079648322445688832*t)) → Converges (552797815422413159207+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨49193067314811913215,91079648322445688832⟩) 0 (⟨552797815422413159207,1023490369077469249536⟩) 13
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (44776623049215465895658+82902719895275009212416*t) → Converges (552797815422413159207+1023490369077469249536*t) := by
    intro hx
    exact hm2 (hb1 (hm1 (hb0 (hm0 hx))))
  let v : Nat := 72492393+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 314125839681280184702035+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 44776623049215465895658+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 552797815422413159207+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=40, r=3; all leaves paid from the same origin. -/
theorem route_40_3 (t : Nat)
    (ih : Salida545875.Restricted (56985196895667367728211+64621732218373901647872*t)) :
    Transfer (56985196895667367728211+64621732218373901647872*t) := by
  have hb0 : Transfer (71392449081696665595+80959687397729501184*t) :=
    GapSkewFast103.paid 56985196895667367728211 64621732218373901647872 71392449081696665595 80959687397729501184 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (4569116741228586598305+5181419993454688075776*t) :=
    GapSkewFast103.paid 56985196895667367728211 64621732218373901647872 4569116741228586598305 5181419993454688075776 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (856709388980359987179+971516248772754014208*t) :=
    GapSkewFast103.paid 56985196895667367728211 64621732218373901647872 856709388980359987179 971516248772754014208 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (8122874206628598396650+9211413321697223245824*t) → Converges (X (71392449081696665595+80959687397729501184*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨8122874206628598396650,9211413321697223245824⟩) 10 (Phase85Unweighted.xp ⟨71392449081696665595,80959687397729501184⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (71392449081696665595+80959687397729501184*t)) → Converges (X (4569116741228586598305+5181419993454688075776*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨71392449081696665595,80959687397729501184⟩) 16 (Phase85Unweighted.xp ⟨4569116741228586598305,5181419993454688075776⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (4569116741228586598305+5181419993454688075776*t)) → Converges (X (856709388980359987179+971516248772754014208*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨4569116741228586598305,5181419993454688075776⟩) 23 (Phase85Unweighted.xp ⟨856709388980359987179,971516248772754014208⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (856709388980359987179+971516248772754014208*t)) → Converges (100282397612698745639+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨856709388980359987179,971516248772754014208⟩) 17 (⟨100282397612698745639,113721152119718805504⟩) 25
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (8122874206628598396650+9211413321697223245824*t) → Converges (100282397612698745639+113721152119718805504*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 118356834+134217728*t
  have hA : 178863074726995+481469424205824*v = 56985196895667367728211+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 8122874206628598396650+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 100282397612698745639+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=40, r=26; all leaves paid from the same origin. -/
theorem route_40_26 (t : Nat)
    (ih : Salida545875.Restricted (85705966770500212905043+193865196655121704943616*t)) :
    Transfer (85705966770500212905043+193865196655121704943616*t) := by
  have hb0 : Transfer (107374532369576443899+242879062193188503552*t) :=
    GapSkewFast103.paid 85705966770500212905043 193865196655121704943616 107374532369576443899 242879062193188503552 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (6871970071652892409761+15544259980364064227328*t) :=
    GapSkewFast103.paid 85705966770500212905043 193865196655121704943616 6871970071652892409761 15544259980364064227328 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (1288494388434917326827+2914548746318262042624*t) :=
    GapSkewFast103.paid 85705966770500212905043 193865196655121704943616 1288494388434917326827 2914548746318262042624 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (12216835682938475394794+27634239965091669737472*t) → Converges (X (107374532369576443899+242879062193188503552*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨12216835682938475394794,27634239965091669737472⟩) 10 (Phase85Unweighted.xp ⟨107374532369576443899,242879062193188503552⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (107374532369576443899+242879062193188503552*t)) → Converges (X (6871970071652892409761+15544259980364064227328*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨107374532369576443899,242879062193188503552⟩) 16 (Phase85Unweighted.xp ⟨6871970071652892409761,15544259980364064227328⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (6871970071652892409761+15544259980364064227328*t)) → Converges (X (1288494388434917326827+2914548746318262042624*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨6871970071652892409761,15544259980364064227328⟩) 23 (Phase85Unweighted.xp ⟨1288494388434917326827,2914548746318262042624⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (1288494388434917326827+2914548746318262042624*t)) → Converges (150825131888129325863+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1288494388434917326827,2914548746318262042624⟩) 17 (⟨150825131888129325863,341163456359156416512⟩) 25
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (12216835682938475394794+27634239965091669737472*t) → Converges (150825131888129325863+341163456359156416512*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 59336385+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 85705966770500212905043+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 12216835682938475394794+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 150825131888129325863+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=40, r=60; all leaves paid from the same origin. -/
theorem route_40_60 (t : Nat)
    (ih : Salida545875.Restricted (423175012799786143732819+581595589965365114830848*t)) :
    Transfer (423175012799786143732819+581595589965365114830848*t) := by
  have hb0 : Transfer (530164011002163838971+728637186579565510656*t) :=
    GapSkewFast103.paid 423175012799786143732819 581595589965365114830848 530164011002163838971 728637186579565510656 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (33930496704138485694369+46632779941092192681984*t) :=
    GapSkewFast103.paid 423175012799786143732819 581595589965365114830848 33930496704138485694369 46632779941092192681984 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (6361968132025966067691+8743646238954786127872*t) :=
    GapSkewFast103.paid 423175012799786143732819 581595589965365114830848 6361968132025966067691 8743646238954786127872 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (60320883029579530122986+82902719895275009212416*t) → Converges (X (530164011002163838971+728637186579565510656*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨60320883029579530122986,82902719895275009212416⟩) 10 (Phase85Unweighted.xp ⟨530164011002163838971,728637186579565510656⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (530164011002163838971+728637186579565510656*t)) → Converges (X (33930496704138485694369+46632779941092192681984*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨530164011002163838971,728637186579565510656⟩) 16 (Phase85Unweighted.xp ⟨33930496704138485694369,46632779941092192681984⟩) 22
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (33930496704138485694369+46632779941092192681984*t)) → Converges (X (6361968132025966067691+8743646238954786127872*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨33930496704138485694369,46632779941092192681984⟩) 23 (Phase85Unweighted.xp ⟨6361968132025966067691,8743646238954786127872⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (6361968132025966067691+8743646238954786127872*t)) → Converges (744702259624438643495+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨6361968132025966067691,8743646238954786127872⟩) 17 (⟨744702259624438643495,1023490369077469249536⟩) 25
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (60320883029579530122986+82902719895275009212416*t) → Converges (744702259624438643495+1023490369077469249536*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 97658217+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 423175012799786143732819+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 60320883029579530122986+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 744702259624438643495+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=52, r=3; all leaves paid from the same origin. -/
theorem route_52_3 (t : Nat)
    (ih : Salida545875.Restricted (61024055159315736581203+64621732218373901647872*t)) :
    Transfer (61024055159315736581203+64621732218373901647872*t) := by
  have hb0 : Transfer (1834858309057314226131+1943032497545508028416*t) :=
    GapSkewFast103.paid 61024055159315736581203 64621732218373901647872 1834858309057314226131 1943032497545508028416 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (8698587539234674849514+9211413321697223245824*t) → Converges (X (1834858309057314226131+1943032497545508028416*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨8698587539234674849514,9211413321697223245824⟩) 27 (Phase85Unweighted.xp ⟨1834858309057314226131,1943032497545508028416⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (1834858309057314226131+1943032497545508028416*t)) → Converges (107389969620181170983+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1834858309057314226131,1943032497545508028416⟩) 9 (⟨107389969620181170983,113721152119718805504⟩) 16
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (8698587539234674849514+9211413321697223245824*t) → Converges (107389969620181170983+113721152119718805504*t) := by
    intro hx
    exact hm1 (hb0 (hm0 hx))
  let v : Nat := 126745442+134217728*t
  have hA : 178863074726995+481469424205824*v = 61024055159315736581203+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 8698587539234674849514+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 107389969620181170983+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=52, r=26; all leaves paid from the same origin. -/
theorem route_52_26 (t : Nat)
    (ih : Salida545875.Restricted (25123092815774680110163+193865196655121704943616*t)) :
    Transfer (25123092815774680110163+193865196655121704943616*t) := by
  have hb0 : Transfer (755395810420920877011+5829097492636524085248*t) :=
    GapSkewFast103.paid 25123092815774680110163 193865196655121704943616 755395810420920877011 5829097492636524085248 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (3581135693847328601834+27634239965091669737472*t) → Converges (X (755395810420920877011+5829097492636524085248*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨3581135693847328601834,27634239965091669737472⟩) 27 (Phase85Unweighted.xp ⟨755395810420920877011,5829097492636524085248⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (755395810420920877011+5829097492636524085248*t)) → Converges (44211551775892945703+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨755395810420920877011,5829097492636524085248⟩) 9 (⟨44211551775892945703,341163456359156416512⟩) 16
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (3581135693847328601834+27634239965091669737472*t) → Converges (44211551775892945703+341163456359156416512*t) := by
    intro hx
    exact hm1 (hb0 (hm0 hx))
  let v : Nat := 17393345+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 25123092815774680110163+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 3581135693847328601834+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 44211551775892945703+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=52, r=60; all leaves paid from the same origin. -/
theorem route_52_60 (t : Nat)
    (ih : Salida545875.Restricted (168726942189938905994323+581595589965365114830848*t)) :
    Transfer (168726942189938905994323+581595589965365114830848*t) := by
  have hb0 : Transfer (5073245804966494273491+17487292477909572255744*t) :=
    GapSkewFast103.paid 168726942189938905994323 581595589965365114830848 5073245804966494273491 17487292477909572255744 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (24050943075396713592554+82902719895275009212416*t) → Converges (X (5073245804966494273491+17487292477909572255744*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨24050943075396713592554,82902719895275009212416⟩) 27 (Phase85Unweighted.xp ⟨5073245804966494273491,17487292477909572255744⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (5073245804966494273491+17487292477909572255744*t)) → Converges (296925223153045846823+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨5073245804966494273491,17487292477909572255744⟩) 9 (⟨296925223153045846823,1023490369077469249536⟩) 16
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (24050943075396713592554+82902719895275009212416*t) → Converges (296925223153045846823+1023490369077469249536*t) := by
    intro hx
    exact hm1 (hb0 (hm0 hx))
  let v : Nat := 38937961+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 168726942189938905994323+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 24050943075396713592554+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 296925223153045846823+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=56, r=3; all leaves paid from the same origin. -/
theorem route_56_3 (t : Nat)
    (ih : Salida545875.Restricted (40829763841073892316243+64621732218373901647872*t)) :
    Transfer (40829763841073892316243+64621732218373901647872*t) := by
  have hb0 : Transfer (57546593136297326587+91079648322445688832*t) :=
    GapSkewFast103.paid 40829763841073892316243 64621732218373901647872 57546593136297326587 91079648322445688832 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (1035838676453351878629+1639433669804022398976*t) :=
    GapSkewFast103.paid 40829763841073892316243 64621732218373901647872 1035838676453351878629 1639433669804022398976 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (818440435716228644841+1295354998363672018944*t) :=
    GapSkewFast103.paid 40829763841073892316243 64621732218373901647872 818440435716228644841 1295354998363672018944 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (5820020876204292585194+9211413321697223245824*t) → Converges (X (57546593136297326587+91079648322445688832*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨5820020876204292585194,9211413321697223245824⟩) 17 (Phase85Unweighted.xp ⟨57546593136297326587,91079648322445688832⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (57546593136297326587+91079648322445688832*t)) → Converges (X (1035838676453351878629+1639433669804022398976*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨57546593136297326587,91079648322445688832⟩) 13 (Phase85Unweighted.xp ⟨1035838676453351878629,1639433669804022398976⟩) 14
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (1035838676453351878629+1639433669804022398976*t)) → Converges (X (818440435716228644841+1295354998363672018944*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1035838676453351878629,1639433669804022398976⟩) 13 (Phase85Unweighted.xp ⟨818440435716228644841,1295354998363672018944⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (818440435716228644841+1295354998363672018944*t)) → Converges (71852109582769044263+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨818440435716228644841,1295354998363672018944⟩) 17 (⟨71852109582769044263,113721152119718805504⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (5820020876204292585194+9211413321697223245824*t) → Converges (71852109582769044263+113721152119718805504*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 84802402+134217728*t
  have hA : 178863074726995+481469424205824*v = 40829763841073892316243+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 5820020876204292585194+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 71852109582769044263+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=56, r=26; all leaves paid from the same origin. -/
theorem route_56_26 (t : Nat)
    (ih : Salida545875.Restricted (134172265934280639140947+193865196655121704943616*t)) :
    Transfer (134172265934280639140947+193865196655121704943616*t) := by
  have hb0 : Transfer (189106085157607766011+273238944967337066496*t) :=
    GapSkewFast103.paid 134172265934280639140947 193865196655121704943616 189106085157607766011 273238944967337066496 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (3403909532836939788261+4918301009412067196928*t) :=
    GapSkewFast103.paid 134172265934280639140947 193865196655121704943616 3403909532836939788261 4918301009412067196928 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (2689508766685977116649+3886064995091016056832*t) :=
    GapSkewFast103.paid 134172265934280639140947 193865196655121704943616 2689508766685977116649 3886064995091016056832 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (19125395674211392829162+27634239965091669737472*t) → Converges (X (189106085157607766011+273238944967337066496*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨19125395674211392829162,27634239965091669737472⟩) 17 (Phase85Unweighted.xp ⟨189106085157607766011,273238944967337066496⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (189106085157607766011+273238944967337066496*t)) → Converges (X (3403909532836939788261+4918301009412067196928*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨189106085157607766011,273238944967337066496⟩) 13 (Phase85Unweighted.xp ⟨3403909532836939788261,4918301009412067196928⟩) 14
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (3403909532836939788261+4918301009412067196928*t)) → Converges (X (2689508766685977116649+3886064995091016056832*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨3403909532836939788261,4918301009412067196928⟩) 13 (Phase85Unweighted.xp ⟨2689508766685977116649,3886064995091016056832⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (2689508766685977116649+3886064995091016056832*t)) → Converges (236115995977918429991+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨2689508766685977116649,3886064995091016056832⟩) 17 (⟨236115995977918429991,341163456359156416512⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (19125395674211392829162+27634239965091669737472*t) → Converges (236115995977918429991+341163456359156416512*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 92890817+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 134172265934280639140947+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 19125395674211392829162+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 236115995977918429991+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=56, r=60; all leaves paid from the same origin. -/
theorem route_56_60 (t : Nat)
    (ih : Salida545875.Restricted (277776115308444865025107+581595589965365114830848*t)) :
    Transfer (277776115308444865025107+581595589965365114830848*t) := by
  have hb0 : Transfer (391505303651931518971+819716834902011199488*t) :=
    GapSkewFast103.paid 277776115308444865025107 581595589965365114830848 391505303651931518971 819716834902011199488 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (7047095465734767341541+14754903028236201590784*t) :=
    GapSkewFast103.paid 277776115308444865025107 581595589965365114830848 7047095465734767341541 14754903028236201590784 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (5568075429716359380969+11658194985273048170496*t) :=
    GapSkewFast103.paid 277776115308444865025107 581595589965365114830848 5568075429716359380969 11658194985273048170496 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (39595203055760777819882+82902719895275009212416*t) → Converges (X (391505303651931518971+819716834902011199488*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨39595203055760777819882,82902719895275009212416⟩) 17 (Phase85Unweighted.xp ⟨391505303651931518971,819716834902011199488⟩) 4
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (391505303651931518971+819716834902011199488*t)) → Converges (X (7047095465734767341541+14754903028236201590784*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨391505303651931518971,819716834902011199488⟩) 13 (Phase85Unweighted.xp ⟨7047095465734767341541,14754903028236201590784⟩) 14
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (7047095465734767341541+14754903028236201590784*t)) → Converges (X (5568075429716359380969+11658194985273048170496*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨7047095465734767341541,14754903028236201590784⟩) 13 (Phase85Unweighted.xp ⟨5568075429716359380969,11658194985273048170496⟩) 19
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (5568075429716359380969+11658194985273048170496*t)) → Converges (488829667355071331111+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨5568075429716359380969,11658194985273048170496⟩) 17 (⟨488829667355071331111,1023490369077469249536⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (39595203055760777819882+82902719895275009212416*t) → Converges (488829667355071331111+1023490369077469249536*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 64103785+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 277776115308444865025107+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 39595203055760777819882+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 488829667355071331111+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=60, r=3; all leaves paid from the same origin. -/
theorem route_60_3 (t : Nat)
    (ih : Salida545875.Restricted (20635472522832048051283+64621732218373901647872*t)) :
    Transfer (20635472522832048051283+64621732218373901647872*t) := by
  have hb0 : Transfer (25852624920473821179+80959687397729501184*t) :=
    GapSkewFast103.paid 20635472522832048051283 64621732218373901647872 25852624920473821179 80959687397729501184 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (523515654639594878949+1639433669804022398976*t) :=
    GapSkewFast103.paid 20635472522832048051283 64621732218373901647872 523515654639594878949 1639433669804022398976 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (413641998727581138921+1295354998363672018944*t) :=
    GapSkewFast103.paid 20635472522832048051283 64621732218373901647872 413641998727581138921 1295354998363672018944 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (2941454213173910320874+9211413321697223245824*t) → Converges (X (25852624920473821179+80959687397729501184*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨2941454213173910320874,9211413321697223245824⟩) 10 (Phase85Unweighted.xp ⟨25852624920473821179,80959687397729501184⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (25852624920473821179+80959687397729501184*t)) → Converges (X (523515654639594878949+1639433669804022398976*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨25852624920473821179,80959687397729501184⟩) 13 (Phase85Unweighted.xp ⟨523515654639594878949,1639433669804022398976⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (523515654639594878949+1639433669804022398976*t)) → Converges (X (413641998727581138921+1295354998363672018944*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨523515654639594878949,1639433669804022398976⟩) 14 (Phase85Unweighted.xp ⟨413641998727581138921,1295354998363672018944⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (413641998727581138921+1295354998363672018944*t)) → Converges (36314249545356917543+113721152119718805504*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨413641998727581138921,1295354998363672018944⟩) 17 (⟨36314249545356917543,113721152119718805504⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (2941454213173910320874+9211413321697223245824*t) → Converges (36314249545356917543+113721152119718805504*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 42859362+134217728*t
  have hA : 178863074726995+481469424205824*v = 20635472522832048051283+64621732218373901647872*t := by
    dsimp [v]
    omega
  have hL : 25495783736228+68630377364883*v = 2941454213173910320874+9211413321697223245824*t := by
    dsimp [v]
    omega
  have hR : 314762762177+847288609443*v = 36314249545356917543+113721152119718805504*t := by
    dsimp [v]
    omega
  have hm : Converges (25495783736228+68630377364883*v) →
      Converges (314762762177+847288609443*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (178863074726995+481469424205824*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce3 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=60, r=26; all leaves paid from the same origin. -/
theorem route_60_26 (t : Nat)
    (ih : Salida545875.Restricted (49356242397664893228115+193865196655121704943616*t)) :
    Transfer (49356242397664893228115+193865196655121704943616*t) := by
  have hb0 : Transfer (61834708208353599483+242879062193188503552*t) :=
    GapSkewFast103.paid 49356242397664893228115 193865196655121704943616 61834708208353599483 242879062193188503552 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (1252152841219160389605+4918301009412067196928*t) :=
    GapSkewFast103.paid 49356242397664893228115 193865196655121704943616 1252152841219160389605 4918301009412067196928 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (989355331333657591785+3886064995091016056832*t) :=
    GapSkewFast103.paid 49356242397664893228115 193865196655121704943616 989355331333657591785 3886064995091016056832 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (7035415689483787319018+27634239965091669737472*t) → Converges (X (61834708208353599483+242879062193188503552*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨7035415689483787319018,27634239965091669737472⟩) 10 (Phase85Unweighted.xp ⟨61834708208353599483,242879062193188503552⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (61834708208353599483+242879062193188503552*t)) → Converges (X (1252152841219160389605+4918301009412067196928*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨61834708208353599483,242879062193188503552⟩) 13 (Phase85Unweighted.xp ⟨1252152841219160389605,4918301009412067196928⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (1252152841219160389605+4918301009412067196928*t)) → Converges (X (989355331333657591785+3886064995091016056832*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨1252152841219160389605,4918301009412067196928⟩) 14 (Phase85Unweighted.xp ⟨989355331333657591785,3886064995091016056832⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (989355331333657591785+3886064995091016056832*t)) → Converges (86856983820787497767+341163456359156416512*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨989355331333657591785,3886064995091016056832⟩) 17 (⟨86856983820787497767,341163456359156416512⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (7035415689483787319018+27634239965091669737472*t) → Converges (86856983820787497767+341163456359156416512*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 34170561+134217728*t
  have hA : 1409284936586323+1444408272617472*v = 49356242397664893228115+193865196655121704943616*t := by
    dsimp [v]
    omega
  have hL : 200884525890929+205891132094649*v = 7035415689483787319018+27634239965091669737472*t := by
    dsimp [v]
    omega
  have hR : 2480055875198+2541865828329*v = 86856983820787497767+341163456359156416512*t := by
    dsimp [v]
    omega
  have hm : Converges (200884525890929+205891132094649*v) →
      Converges (2480055875198+2541865828329*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (1409284936586323+1444408272617472*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce26 v hm hi
  rw [hA] at h
  exact h

/-- Physical route s=60, r=60; all leaves paid from the same origin. -/
theorem route_60_60 (t : Nat)
    (ih : Salida545875.Restricted (386825288426950824055891+581595589965365114830848*t)) :
    Transfer (386825288426950824055891+581595589965365114830848*t) := by
  have hb0 : Transfer (484624186840940994555+728637186579565510656*t) :=
    GapSkewFast103.paid 386825288426950824055891 581595589965365114830848 484624186840940994555 728637186579565510656 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb1 : Transfer (9813639783529055139813+14754903028236201590784*t) :=
    GapSkewFast103.paid 386825288426950824055891 581595589965365114830848 9813639783529055139813 14754903028236201590784 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hb2 : Transfer (7753986989455055912937+11658194985273048170496*t) :=
    GapSkewFast103.paid 386825288426950824055891 581595589965365114830848 7753986989455055912937 11658194985273048170496 t ih
      (by decide +kernel) (by intro w; omega) (by intro w; omega)
      (by intro w; omega) (by intro w; omega)
  have hm0 : Converges (55139463036124842047210+82902719895275009212416*t) → Converges (X (484624186840940994555+728637186579565510656*t)) := by
    have h := Phase85Unweighted.shift_meet (⟨55139463036124842047210,82902719895275009212416⟩) 10 (Phase85Unweighted.xp ⟨484624186840940994555,728637186579565510656⟩) 0
      (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm1 : Converges (Y (484624186840940994555+728637186579565510656*t)) → Converges (X (9813639783529055139813+14754903028236201590784*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨484624186840940994555,728637186579565510656⟩) 13 (Phase85Unweighted.xp ⟨9813639783529055139813,14754903028236201590784⟩) 11
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm2 : Converges (Y (9813639783529055139813+14754903028236201590784*t)) → Converges (X (7753986989455055912937+11658194985273048170496*t)) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨9813639783529055139813,14754903028236201590784⟩) 14 (Phase85Unweighted.xp ⟨7753986989455055912937,11658194985273048170496⟩) 20
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    rw [Phase85Unweighted.xp_at] at h
    exact h
  have hm3 : Converges (Y (7753986989455055912937+11658194985273048170496*t)) → Converges (680734111557096815399+1023490369077469249536*t) := by
    have h := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨7753986989455055912937,11658194985273048170496⟩) 17 (⟨680734111557096815399,1023490369077469249536⟩) 23
      (by decide +kernel) t
    rw [Phase85Unweighted.yp_at] at h
    exact h
  have middle : Converges (55139463036124842047210+82902719895275009212416*t) → Converges (680734111557096815399+1023490369077469249536*t) := by
    intro hx
    exact hm3 (hb2 (hm2 (hb1 (hm1 (hb0 (hm0 hx))))))
  let v : Nat := 89269609+134217728*t
  have hA : 3228169428030547+4333224817852416*v = 386825288426950824055891+581595589965365114830848*t := by
    dsimp [v]
    omega
  have hL : 460154840380487+617673396283947*v = 55139463036124842047210+82902719895275009212416*t := by
    dsimp [v]
    omega
  have hR : 5680923955316+7625597484987*v = 680734111557096815399+1023490369077469249536*t := by
    dsimp [v]
    omega
  have hm : Converges (460154840380487+617673396283947*v) →
      Converges (5680923955316+7625597484987*v) := by
    rw [hL,hR]
    exact middle
  have hi : Salida545875.Restricted (3228169428030547+4333224817852416*v) := by
    rw [hA]
    exact ih
  have h := Entrada545875Between.reduce60 v hm hi
  rw [hA] at h
  exact h

/-- Exactly the union of the 27 proved arithmetic progressions; the input
    remains the origin-scoped Restricted hypothesis for each progression. -/
def Selected (t i : Nat) : Prop :=
  i = 44868622104722261169235+64621732218373901647872*t ∨
  i = 73589391979555106346067+193865196655121704943616*t ∨
  i = 23328044698597627286611+581595589965365114830848*t ∨
  i = 24674330786480416904275+64621732218373901647872*t ∨
  i = 182638565098061065376851+193865196655121704943616*t ∨
  i = 132377217817103586317395+581595589965365114830848*t ∨
  i = 8518897731886941492307+64621732218373901647872*t ∨
  i = 37239667606719786669139+193865196655121704943616*t ∨
  i = 568573910291127422440531+581595589965365114830848*t ∨
  i = 52946338632018998875219+64621732218373901647872*t ∨
  i = 146288840725225745699923+193865196655121704943616*t ∨
  i = 96027493444268266640467+581595589965365114830848*t ∨
  i = 12557755995535310345299+64621732218373901647872*t ∨
  i = 170521990307115958817875+193865196655121704943616*t ∨
  i = 314125839681280184702035+581595589965365114830848*t ∨
  i = 56985196895667367728211+64621732218373901647872*t ∨
  i = 85705966770500212905043+193865196655121704943616*t ∨
  i = 423175012799786143732819+581595589965365114830848*t ∨
  i = 61024055159315736581203+64621732218373901647872*t ∨
  i = 25123092815774680110163+193865196655121704943616*t ∨
  i = 168726942189938905994323+581595589965365114830848*t ∨
  i = 40829763841073892316243+64621732218373901647872*t ∨
  i = 134172265934280639140947+193865196655121704943616*t ∨
  i = 277776115308444865025107+581595589965365114830848*t ∨
  i = 20635472522832048051283+64621732218373901647872*t ∨
  i = 49356242397664893228115+193865196655121704943616*t ∨
  i = 386825288426950824055891+581595589965365114830848*t

theorem allRoutes (t : Nat)
    (ih : ∀ i, Selected t i → Salida545875.Restricted i) :
    ∀ i, Selected t i → Transfer i := by
  intro i hi
  rcases hi with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26
  · rw [h0]
    exact route_4_3 t (ih _ (by simp [Selected]))
  · rw [h1]
    exact route_4_26 t (ih _ (by simp [Selected]))
  · rw [h2]
    exact route_4_60 t (ih _ (by simp [Selected]))
  · rw [h3]
    exact route_8_3 t (ih _ (by simp [Selected]))
  · rw [h4]
    exact route_8_26 t (ih _ (by simp [Selected]))
  · rw [h5]
    exact route_8_60 t (ih _ (by simp [Selected]))
  · rw [h6]
    exact route_24_3 t (ih _ (by simp [Selected]))
  · rw [h7]
    exact route_24_26 t (ih _ (by simp [Selected]))
  · rw [h8]
    exact route_24_60 t (ih _ (by simp [Selected]))
  · rw [h9]
    exact route_28_3 t (ih _ (by simp [Selected]))
  · rw [h10]
    exact route_28_26 t (ih _ (by simp [Selected]))
  · rw [h11]
    exact route_28_60 t (ih _ (by simp [Selected]))
  · rw [h12]
    exact route_36_3 t (ih _ (by simp [Selected]))
  · rw [h13]
    exact route_36_26 t (ih _ (by simp [Selected]))
  · rw [h14]
    exact route_36_60 t (ih _ (by simp [Selected]))
  · rw [h15]
    exact route_40_3 t (ih _ (by simp [Selected]))
  · rw [h16]
    exact route_40_26 t (ih _ (by simp [Selected]))
  · rw [h17]
    exact route_40_60 t (ih _ (by simp [Selected]))
  · rw [h18]
    exact route_52_3 t (ih _ (by simp [Selected]))
  · rw [h19]
    exact route_52_26 t (ih _ (by simp [Selected]))
  · rw [h20]
    exact route_52_60 t (ih _ (by simp [Selected]))
  · rw [h21]
    exact route_56_3 t (ih _ (by simp [Selected]))
  · rw [h22]
    exact route_56_26 t (ih _ (by simp [Selected]))
  · rw [h23]
    exact route_56_60 t (ih _ (by simp [Selected]))
  · rw [h24]
    exact route_60_3 t (ih _ (by simp [Selected]))
  · rw [h25]
    exact route_60_26 t (ih _ (by simp [Selected]))
  · rw [h26]
    exact route_60_60 t (ih _ (by simp [Selected]))

end Nueve1107
