import CollatzResidualBase0Rank0A11855
namespace A1563Bridge

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open CollatzResidualBase0Rank0A11Favorable (PriorAdmitted Removed)
open Base0Lift1Direct (a1)
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Only sources completely outside the subject row. -/
def Exterior : Prop :=
  ∀ i, PriorAdmitted i → ¬Removed i → i%2048≠443 → i%256≠205 →
    i%512≠343 → i%2048≠1563 → Transfer i

def Safe (i : Nat) : Prop :=
  ((i%2048=1923 ∨ i%2048=1899) ∧ i%3=1) ∨ (i%2048=2045 ∧ i%27=24)

def Sources : Prop := ∀ i, Safe i → Transfer i

private theorem origin117_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase117.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase117.a
  omega

private theorem origin63_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase63.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase63.a
  omega

private theorem origin59_mod54 (j : Nat) : Base0Lift59Direct.a59 j%54=9 := by
  unfold Base0Lift59Direct.a59
  simp only [Nat.reducePow]
  omega

private theorem origin1_mod54 (j : Nat) : a1 j%54=9 := by
  unfold a1
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem guardedAdmitted {i : Nat} (odd : i%2=1) (eligible : Eligible0 i)
    (no15 : i%32≠15) (direct : ¬Base0Direct27.Direct i) (no45 : i%196608≠45)
    (no103 : i%128≠103) (no17 : i%32≠17) (no54 : i%54≠9) : PriorAdmitted i := by
  refine ⟨odd,eligible,no15,direct,noCylinder45 no45,no103,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
  · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
  · exact fun hit => no17 (Base0K1L15.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
  · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
  · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
  · intro p eq
    exact no54 (eq.symm ▸ origin59_mod54 p)
  · intro n eq
    exact no54 (eq.symm ▸ origin1_mod54 n)
  · rintro ⟨n,eq⟩
    exact no54 (eq.symm ▸ origin63_mod54 n)
  · rintro ⟨n,eq⟩
    exact no54 (eq.symm ▸ origin117_mod54 n)


private theorem noBank {i s : Nat} (h : Safe i) (row : A11Favorable.Bank i s) : False := by
  unfold Safe at h
  cases row <;> unfold A11Favorable.a at h <;> omega

theorem sources (rem : Exterior) : Sources := by
  intro i hi
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  have nb : ¬Removed i := by
    rintro ⟨_,_,_,_,_,row,_,_,_⟩
    exact noBank hi row
  unfold Safe at hi
  have el : Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨m,hm⟩; omega
    · rintro ⟨m,hm⟩; omega
    · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,e,eq,book,_⟩)
      · omega
      · have multiple : 81*b+25=32*(4^k*e) := by simpa [Nat.mul_assoc] using book
        omega
  exact rem i (guardedAdmitted (by omega) el (by omega) direct (by omega)
    (by omega) (by omega) (by omega)) nb (by omega) (by omega) (by omega) (by omega)

private theorem safe125 {i : Nat} (m : Nat) (h : i+125=6144*m) : Safe i :=
  Or.inl ⟨Or.inl (by omega), by omega⟩
private theorem safe149 {i : Nat} (m : Nat) (h : i+149=6144*m) : Safe i :=
  Or.inl ⟨Or.inr (by omega), by omega⟩
private theorem safe3 {i : Nat} (m : Nat) (h : i+3=55296*m) : Safe i :=
  Or.inr ⟨by omega,by omega⟩

private theorem transport {p q l m k d k' d' cost : Nat} {s s' : String}
    (pX : Path (X p) l m k d s) (pY : Path (Y p) q k' d' cost s')
    (tr : Transfer p) : Converges m → Converges k' := by
  intro hm
  have x := converges_shift (X p) l
  have y := converges_shift (Y p) q
  rw [pX.1] at x
  rw [pY.1] at y
  exact y.mpr (tr (x.mp hm))

def stepL (t : Nat) := 267181325549568*t-125
theorem stepLSafe (t : Nat) (ht : 0<t) : Safe (stepL t) := by
  apply safe125 (43486543872*t)
  unfold stepL
  omega
theorem stepLX (t : Nat) (ht : 0<t) :
    Path (X (stepL t)) 40 (3^34*t-1) 28 8531944074072677 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOOOOOOOOOOO" := by
  have base : Path 801543976648331 40 16677181699666568 28 8531944074072677 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOOOOOOOOOOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (stepL (j+1))=801543976648331+801543976648704*j by unfold X stepL; omega,
      show 3^34*(j+1)-1=16677181699666568+16677181699666569*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem stepLY (t : Nat) (ht : 0<t) :
    Path (Y (stepL t)) 40 (3^28*t-7) 20 4001580270923 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEEOEOOEOOEO" := by
  have base : Path 7213895789834981 40 22876792454954 20 4001580270923 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEEOEOOEOOEO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (stepL (j+1))=7213895789834981+7213895789838336*j by unfold Y stepL; omega,
      show 3^28*(j+1)-7=22876792454954+22876792454961*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=6561) base (by decide) (by decide) j

theorem stepLMove (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^34*t-1) → Converges (3^28*t-7) :=
  transport (stepLX t ht) (stepLY t ht) (paid _ (stepLSafe t ht))

def stepR (t : Nat) := 361102068154368*t-149
theorem stepRSafe (t : Nat) (ht : 0<t) : Safe (stepR t) := by
  apply safe149 (58773123072*t)
  unfold stepR
  omega
theorem stepRX (t : Nat) (ht : 0<t) :
    Path (X (stepR t)) 23 (3^28*t-7) 11 20110159 "OOEEEOOEEEOEEOOEEOEOOEO" := by
  have base : Path 1083306204462659 23 22876792454954 11 20110159 "OOEEEOOEEEOEEOOEEOEOOEO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (stepR (j+1))=1083306204462659+1083306204463104*j by unfold X stepR; omega,
      show 3^28*(j+1)-7=22876792454954+22876792454961*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=129140163) base (by decide) (by decide) j

theorem stepRY (t : Nat) (ht : 0<t) :
    Path (Y (stepR t)) 23 (3^26*t-1) 7 365953 "OEEOOEEEEOEEOEOEEEOEEEE" := by
  have base : Path 9749755840163933 23 2541865828328 7 365953 "OEEOOEEEEOEEOEOEEEOEEEE" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (stepR (j+1))=9749755840163933+9749755840167936*j by unfold Y stepR; omega,
      show 3^26*(j+1)-1=2541865828328+2541865828329*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1162261467) base (by decide) (by decide) j

theorem stepRMove (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^28*t-7) → Converges (3^26*t-1) :=
  transport (stepRX t ht) (stepRY t ht) (paid _ (stepRSafe t ht))

def endXL4 (t : Nat) := 84537841287168*t-125
theorem endXL4Safe (t : Nat) (ht : 0<t) : Safe (endXL4 t) := by
  apply safe125 (13759414272*t)
  unfold endXL4
  omega
theorem endXL4X (t : Nat) (ht : 0<t) :
    Path (X (endXL4 t)) 32 (3^30*t-1) 20 1296275614277 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOOO" := by
  have base : Path 253613523861131 32 205891132094648 20 1296275614277 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (endXL4 (j+1))=253613523861131+253613523861504*j by unfold X endXL4; omega,
      show 3^30*(j+1)-1=205891132094648+205891132094649*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) j

theorem endXL4Y (t : Nat) (ht : 0<t) :
    Path (Y (endXL4 t)) 32 (3^27*t-10) 15 5190910025 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEEO" := by
  have base : Path 2282521714750181 32 7625597484977 15 5190910025 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEEO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (endXL4 (j+1))=2282521714750181+2282521714753536*j by unfold Y endXL4; omega,
      show 3^27*(j+1)-10=7625597484977+7625597484987*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) j

theorem endXL4Move (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^30*t-1) → Converges (3^27*t-10) :=
  transport (endXL4X t ht) (endXL4Y t ht) (paid _ (endXL4Safe t ht))

def endXL8 (t : Nat) := 52776558133248*t-125
theorem endXL8Safe (t : Nat) (ht : 0<t) : Safe (endXL8 t) := by
  apply safe125 (8589934592*t)
  unfold endXL8
  omega
theorem endXL8X (t : Nat) (ht : 0<t) :
    Path (X (endXL8 t)) 44 (3^34*t-1) 32 691158938255692277 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOOOOOOOOOOOOOOO" := by
  have base : Path 158329674399371 44 16677181699666568 32 691158938255692277 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOOOOOOOOOOOOOOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (endXL8 (j+1))=158329674399371+158329674399744*j by unfold X endXL8; omega,
      show 3^34*(j+1)-1=16677181699666568+16677181699666569*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=9) base (by decide) (by decide) j

theorem endXL8Y (t : Nat) (ht : 0<t) :
    Path (Y (endXL8 t)) 44 (3^27*t-10) 23 139928504520425 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEEOEOOEOOEOOEOO" := by
  have base : Path 1424967069594341 44 7625597484977 23 139928504520425 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEEOEOOEOOEOOEOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (endXL8 (j+1))=1424967069594341+1424967069597696*j by unfold Y endXL8; omega,
      show 3^27*(j+1)-10=7625597484977+7625597484987*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) j

theorem endXL8Move (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^34*t-1) → Converges (3^27*t-10) :=
  transport (endXL8X t ht) (endXL8Y t ht) (paid _ (endXL8Safe t ht))

def endXR (t : Nat) := 90275517038592*t-149
theorem endXRSafe (t : Nat) (ht : 0<t) : Safe (endXR t) := by
  apply safe149 (14693280768*t)
  unfold endXR
  omega
theorem endXRX (t : Nat) (ht : 0<t) :
    Path (X (endXR t)) 21 (3^27*t-10) 10 5305285 "OOEEEOOEEEOEEOOEEOEOO" := by
  have base : Path 270826551115331 21 7625597484977 10 5305285 "OOEEEOOEEEOEEOOEEOEOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (endXR (j+1))=270826551115331+270826551115776*j by unfold X endXR; omega,
      show 3^27*(j+1)-10=7625597484977+7625597484987*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=129140163) base (by decide) (by decide) j

theorem endXRY (t : Nat) (ht : 0<t) :
    Path (Y (endXR t)) 21 (3^26*t-4) 7 365953 "OEEOOEEEEOEEOEOEEEOEE" := by
  have base : Path 2437438960037981 21 2541865828325 7 365953 "OEEOOEEEEOEEOEOEEEOEE" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (endXR (j+1))=2437438960037981+2437438960041984*j by unfold Y endXR; omega,
      show 3^26*(j+1)-4=2541865828325+2541865828329*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1162261467) base (by decide) (by decide) j

theorem endXRMove (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^27*t-10) → Converges (3^26*t-4) :=
  transport (endXRX t ht) (endXRY t ht) (paid _ (endXRSafe t ht))

def endYL4 (t : Nat) := 126806761930752*t-125
theorem endYL4Safe (t : Nat) (ht : 0<t) : Safe (endYL4 t) := by
  apply safe125 (20639121408*t)
  unfold endYL4
  omega
theorem endYL4X (t : Nat) (ht : 0<t) :
    Path (X (endYL4 t)) 31 (3^30*t-1) 19 431376043543 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOO" := by
  have base : Path 380420285791883 31 205891132094648 19 431376043543 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (endYL4 (j+1))=380420285791883+380420285792256*j by unfold X endYL4; omega,
      show 3^30*(j+1)-1=205891132094648+205891132094649*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) j

theorem endYL4Y (t : Nat) (ht : 0<t) :
    Path (Y (endYL4 t)) 31 (3^27*t-7) 14 1014475459 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEE" := by
  have base : Path 3423782572126949 31 7625597484980 14 1014475459 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEE" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (endYL4 (j+1))=3423782572126949+3423782572130304*j by unfold Y endYL4; omega,
      show 3^27*(j+1)-7=7625597484980+7625597484987*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) j

theorem endYL4Move (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^30*t-1) → Converges (3^27*t-7) :=
  transport (endYL4X t ht) (endYL4Y t ht) (paid _ (endYL4Safe t ht))

def endYL8 (t : Nat) := 79164837199872*t-125
theorem endYL8Safe (t : Nat) (ht : 0<t) : Safe (endYL8 t) := by
  apply safe125 (12884901888*t)
  unfold endYL8
  omega
theorem endYL8X (t : Nat) (ht : 0<t) :
    Path (X (endYL8 t)) 43 (3^34*t-1) 31 230383380720890023 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOOOOOOOOOOOOOO" := by
  have base : Path 237494511599243 43 16677181699666568 31 230383380720890023 "OOEOEEOOEEEEEOEEEEOOOOOOOOOOOOOOOOOOOOOOOOO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (endYL8 (j+1))=237494511599243+237494511599616*j by unfold X endYL8; omega,
      show 3^34*(j+1)-1=16677181699666568+16677181699666569*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) j

theorem endYL8Y (t : Nat) (ht : 0<t) :
    Path (Y (endYL8 t)) 43 (3^27*t-7) 22 43710803832739 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEEOEOOEOOEOOEO" := by
  have base : Path 2137450604393189 43 7625597484980 22 43710803832739 "OEEEOOEOEEOOOEEOEOEOOEEEOEEOOEEOEOOEOOEOOEO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (endYL8 (j+1))=2137450604393189+2137450604396544*j by unfold Y endYL8; omega,
      show 3^27*(j+1)-7=7625597484980+7625597484987*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) j

theorem endYL8Move (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^34*t-1) → Converges (3^27*t-7) :=
  transport (endYL8X t ht) (endYL8Y t ht) (paid _ (endYL8Safe t ht))

def endYR (t : Nat) := 1410554953728*t-3
theorem endYRSafe (t : Nat) (ht : 0<t) : Safe (endYR t) := by
  apply safe3 (25509168*t)
  unfold endYR
  omega
theorem endYRX (t : Nat) (ht : 0<t) :
    Path (X (endYR t)) 15 (3^27*t-7) 10 183967 "OEOOEOOEOOEOOEO" := by
  have base : Path 4231664861177 15 7625597484980 10 183967 "OEOOEOOEOOEOOEO" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show X (endYR (j+1))=4231664861177+4231664861184*j by unfold X endYR; omega,
      show 3^27*(j+1)-7=7625597484980+7625597484987*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=129140163) base (by decide) (by decide) j

theorem endYRY (t : Nat) (ht : 0<t) :
    Path (Y (endYR t)) 15 (3^28*t-34) 9 86551 "OOEEEOOOOEOOOEE" := by
  have base : Path 38084983750595 15 22876792454927 9 86551 "OOEEEOOOOEOOOEE" := by unfold Path; decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [show Y (endYR (j+1))=38084983750595+38084983750656*j by unfold Y endYR; omega,
      show 3^28*(j+1)-34=22876792454927+22876792454961*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1162261467) base (by decide) (by decide) j

theorem endYRMove (paid : Sources) (t : Nat) (ht : 0<t) :
    Converges (3^27*t-7) → Converges (3^28*t-34) :=
  transport (endYRX t ht) (endYRY t ht) (paid _ (endYRSafe t ht))


theorem step8 (paid : Sources) {t : Nat} (ht : 0<t) :
    Converges (3^34*t-1) → Converges (3^26*t-1) :=
  fun h => stepRMove paid t ht (stepLMove paid t ht h)

def Both (t : Nat) : Prop := Converges (3^26*t-4) ∧ Converges (3^28*t-34)

theorem reduce (paid : Sources) (p t : Nat) (ht : 0<t) :
    Converges (3^(30+4*p)*t-1) → Both t := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    match p with
    | 0 =>
      exact fun h => ⟨endXRMove paid t ht (endXL4Move paid t ht h),
                       endYRMove paid t ht (endYL4Move paid t ht h)⟩
    | 1 =>
      exact fun h => ⟨endXRMove paid t ht (endXL8Move paid t ht h),
                       endYRMove paid t ht (endYL8Move paid t ht h)⟩
    | n+2 =>
      intro h
      have pos : 0 < 3^(4+4*n)*t := Nat.mul_pos (Nat.pow_pos (by decide)) ht
      rw [show 30+4*(n+2)=34+(4+4*n) by omega, Nat.pow_add, Nat.mul_assoc] at h
      have g := step8 paid pos h
      rw [← Nat.mul_assoc, ← Nat.pow_add, show 26+(4+4*n)=30+4*n by omega] at g
      exact ih n (by omega) g

def A (J z : Nat) := 3^(81+11*J)*z-1
def v (J z : Nat) := 3^(52+7*J)*z-2

theorem both_of_sources (paid : Sources) (J z : Nat) (hz : 0<z) :
    Converges (A J z) → Converges (X (v J z)) ∧ Converges (Y (v J z)) := by
  let t := 3^(27+7*J)*z
  have ht : 0<t := Nat.mul_pos (Nat.pow_pos (by decide)) hz
  have iso : A J z = 3^(30+4*(6+J))*t-1 := by
    unfold A t
    rw [← Nat.mul_assoc, ← Nat.pow_add, show 30+4*(6+J)+(27+7*J)=81+11*J by omega]
  have vi : v J z=3^25*t-2 := by
    unfold v t
    rw [← Nat.mul_assoc, ← Nat.pow_add, show 25+(27+7*J)=52+7*J by omega]
  rw [iso,vi,show X (3^25*t-2)=3^26*t-4 by unfold X; simp only [Nat.reducePow]; omega,
      show Y (3^25*t-2)=3^28*t-34 by unfold Y; simp only [Nat.reducePow]; omega]
  exact reduce paid (6+J) t ht

theorem bridge (rem : Exterior) (J z : Nat) (hz : 0<z) :
    Converges (A J z) → Converges (X (v J z)) :=
  fun h => (both_of_sources (sources rem) J z hz h).1

theorem bypass (rem : Exterior) (J z : Nat) (hz : 0<z) :
    Converges (A J z) → Converges (Y (v J z)) :=
  fun h => (both_of_sources (sources rem) J z hz h).2
end A1563Bridge
