import CollatzResidualBase0Rank0K1Q6

namespace Base0K1Direct17

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a (q : Nat) := Base0K1FirstCut.a q

def Residue (M : Nat) : Prop :=
  M%131072=3985 ∨ M%131072=23689 ∨ M%131072=84687 ∨ M%131072=28191

def Good (q n d M : Nat) : Prop :=
  q%3=0 ∧ d%2=1 ∧ 687+729*q=2^(18+n)*d ∧
  2*M+1=3^(11+n)*d ∧ Residue M

def Removed (i : Nat) : Prop :=
  ∃ q n d M, i=a q ∧ Good q n d M

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i →
    ¬Base0K1Q6.Removed i → ¬Removed i → Transfer i

theorem qPhase2 {q n d : Nat} (entry : 687+729*q=2^(18+n)*d) :
    q%262144=217913 := by
  have pow : 2^(18+n)=262144*2^n := by
    rw [Nat.pow_add]
  rw [pow] at entry
  have linentry : 687+729*q=262144*(2^n*d) := by
    simpa only [Nat.mul_assoc] using entry
  have linear : q+44231+262144*(431*q+406)=262144*(154985*(2^n*d)) := by
    omega
  have shifted : (q+44231)%262144=0 := by omega
  omega

theorem qSplit {q n d : Nat} (entry : 687+729*q=2^(18+n)*d) :
    q=217913+262144*(q/262144) := by
  have ph := qPhase2 entry
  omega

theorem qPhase3 {q n d : Nat} (entry : 687+729*q=2^(18+n)*d)
    (three : q%3=0) : q%196608=86841 := by
  have split := qSplit entry
  omega

theorem xPrefix (q : Nat) :
    Path (X (a q)) 7 (686+729*q) 2 67 "OEEEEEO" := by
  exact Base0K1FirstCut.aX q

theorem aPhase128 (q : Nat) : a q%128=49 := by
  unfold a Base0K1FirstCut.a
  omega

theorem yPrefix {q n d : Nat} (entry : 687+729*q=2^(18+n)*d) :
    Path (Y (a q)) 25 (2^n*3^11*d-1) 11 634939
      "OOOOOOEEOEEOOEEOEEOEEEEEE" := by
  let t := q/262144
  have split : q=217913+262144*t := qSplit entry
  have pow : 2^(18+n)=262144*2^n := by
    rw [Nat.pow_add]
  have core : 2^n*d=606+729*t := by
    rw [pow, split] at entry
    have linentry : 687+729*(217913+262144*t)=262144*(2^n*d) := by
      simpa only [Nat.mul_assoc] using entry
    omega
  have book : Path 20333985599 25 107351081 11 634939
      "OOOOOOEEOEEOOEEOEEOEEEEEE" := by
    unfold Path
    decide +kernel
  have lifted := liftAffine (da:=24461180928) (db:=129140163) (z:=729)
    book (by decide) (by decide) t
  rw [show Y (a q)=20333985599+24461180928*t by
    unfold Y a Base0K1FirstCut.a
    omega]
  have target : 2^n*3^11*d-1=107351081+129140163*t := by
    change 2^n*177147*d-1=107351081+129140163*t
    rw [show 2^n*177147*d=177147*(2^n*d) by ac_rfl, core]
    omega
  rw [target]
  exact lifted

theorem suffix3985 (t : Nat) :
    Path (2187*(3985+131072*t)+1093) 17 (200+6561*t) 1 65536
      "EEEEEEEEEEEEEEEEO" ∧
    Path (3985+131072*t) 17 (200+6561*t) 8 68815
      "OEOEEOEOEOOOEEOEE" := by
  constructor
  · have book : Path 8716288 17 200 1 65536 "EEEEEEEEEEEEEEEEO" := by
      unfold Path
      decide +kernel
    have lifted := liftAffine (da:=286654464) (db:=6561) (z:=2187)
      book (by decide) (by decide) t
    rw [show 2187*(3985+131072*t)+1093=8716288+286654464*t by omega]
    exact lifted
  · have book : Path 3985 17 200 8 68815 "OEOEEOEOEOOOEEOEE" := by
      unfold Path
      decide +kernel
    exact liftAffine (da:=131072) (db:=6561) (z:=1)
      book (by decide) (by decide) t

theorem suffix23689 (t : Nat) :
    Path (2187*(23689+131072*t)+1093) 17 (10673+59049*t) 3 90184
      "EEEOEEEEEEEEEOEEO" ∧
    Path (23689+131072*t) 17 (10673+59049*t) 10 119695
      "OEOOOEOOOOOEOEEEE" := by
  constructor
  · have book : Path 51808936 17 10673 3 90184 "EEEOEEEEEEEEEOEEO" := by
      unfold Path
      decide +kernel
    have lifted := liftAffine (da:=286654464) (db:=59049) (z:=2187)
      book (by decide) (by decide) t
    rw [show 2187*(23689+131072*t)+1093=51808936+286654464*t by omega]
    exact lifted
  · have book : Path 23689 17 10673 10 119695 "OEOOOEOOOOOEOEEEE" := by
      unfold Path
      decide +kernel
    exact liftAffine (da:=131072) (db:=59049) (z:=1)
      book (by decide) (by decide) t

theorem suffix84687 (t : Nat) :
    Path (2187*(84687+131072*t)+1093) 17 (38153+59049*t) 3 77842
      "EOEEEEEEEEEEOEEEO" ∧
    Path (84687+131072*t) 17 (38153+59049*t) 10 107353
      "OOOOEEOOOOEOEEOEE" := by
  constructor
  · have book : Path 185211562 17 38153 3 77842 "EOEEEEEEEEEEOEEEO" := by
      unfold Path
      decide +kernel
    have lifted := liftAffine (da:=286654464) (db:=59049) (z:=2187)
      book (by decide) (by decide) t
    rw [show 2187*(84687+131072*t)+1093=185211562+286654464*t by omega]
    exact lifted
  · have book : Path 84687 17 38153 10 107353 "OOOOEEOOOOEOEEOEE" := by
      unfold Path
      decide +kernel
    exact liftAffine (da:=131072) (db:=59049) (z:=1)
      book (by decide) (by decide) t

theorem suffix28191 (t : Nat) :
    Path (2187*(28191+131072*t)+1093) 17 (12701+59049*t) 3 65602
      "EOEEOEEEEEEEEEEEO" ∧
    Path (28191+131072*t) 17 (12701+59049*t) 10 95113
      "OOOOOEOEOEOOEEOEE" := by
  constructor
  · have book : Path 61654810 17 12701 3 65602 "EOEEOEEEEEEEEEEEO" := by
      unfold Path
      decide +kernel
    have lifted := liftAffine (da:=286654464) (db:=59049) (z:=2187)
      book (by decide) (by decide) t
    rw [show 2187*(28191+131072*t)+1093=61654810+286654464*t by omega]
    exact lifted
  · have book : Path 28191 17 12701 10 95113 "OOOOOEOEOEOOEEOEE" := by
      unfold Path
      decide +kernel
    exact liftAffine (da:=131072) (db:=59049) (z:=1)
      book (by decide) (by decide) t

theorem evenTail (v : Nat) : Path (2*v) 1 v 0 0 "E" := by
  have book : Path 0 1 0 0 0 "E" := by
    unfold Path
    decide +kernel
  simpa using Base0Variable620.liftPath book v

theorem oddRunThenEven (h c : Nat) (odd : c%2=1) :
    orbit (2^h*c-1) (h+1)=(3^h*c-1)/2 := by
  have positive : 0<c := by omega
  have first := Base0Direct27.oddPrefix h c positive
  have oddProduct : (3^h*c)%2=1 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    simp [odd]
  have positiveProduct : 0<3^h*c := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  let v := (3^h*c-1)/2
  have ev : 3^h*c-1=2*v := by
    dsimp [v]
    omega
  have tail := evenTail v
  rw [← ev] at tail
  rw [orbit_add, first.1, tail.1]

theorem physicalRun (h c : Nat) (odd : c%2=1) :
    Path (2^h*c-1) h (3^h*c-1) h (Base0Direct27.oddCost h)
      (Base0Direct27.oddWord h) ∧
    Path (3^h*c-1) 1 ((3^h*c-1)/2) 0 0 "E" := by
  have positive : 0<c := by omega
  have first := Base0Direct27.oddPrefix h c positive
  have oddProduct : (3^h*c)%2=1 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    simp [odd]
  have positiveProduct : 0<3^h*c := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  let v := (3^h*c-1)/2
  have ev : 3^h*c-1=2*v := by dsimp [v]; omega
  have tail := evenTail v
  rw [← ev] at tail
  exact ⟨first,tail⟩

theorem xToHigh {q n d M : Nat} (good : Good q n d M) :
    orbit (X (a q)) (n+26)=2187*M+1093 := by
  rcases good with ⟨_, odd, entry, meet, _⟩
  have atCut : 686+729*q=2^(18+n)*d-1 := by omega
  have run := oddRunThenEven (18+n) d odd
  rw [← atCut] at run
  have powers : 3^(18+n)*d=2187*(2*M+1) := by
    calc
      3^(18+n)*d = 3^7*(3^(11+n)*d) := by
        rw [show 18+n=7+(11+n) by omega, Nat.pow_add]
        ac_rfl
      _ = 2187*(2*M+1) := by rw [meet]
  have high : (3^(18+n)*d-1)/2=2187*M+1093 := by omega
  calc
    orbit (X (a q)) (n+26) = orbit (686+729*q) ((18+n)+1) := by
      rw [show n+26=7+((18+n)+1) by omega, orbit_add, (xPrefix q).1]
    _ = (3^(18+n)*d-1)/2 := run
    _ = 2187*M+1093 := high

theorem yToLow {q n d M : Nat} (good : Good q n d M) :
    orbit (Y (a q)) (n+26)=M := by
  rcases good with ⟨_, odd, entry, meet, _⟩
  have oddC : (3^11*d)%2=1 := by
    rw [Nat.mul_mod]
    simp [odd]
  have run := oddRunThenEven n (3^11*d) oddC
  have same : 3^n*(3^11*d)=2*M+1 := by
    calc
      3^n*(3^11*d) = 3^(11+n)*d := by
        rw [Nat.pow_add]
        ac_rfl
      _ = 2*M+1 := meet.symm
  have low : (3^n*(3^11*d)-1)/2=M := by omega
  have first := yPrefix entry
  have atCut : 2^n*3^11*d-1=2^n*(3^11*d)-1 := by ac_rfl
  rw [atCut] at first
  calc
    orbit (Y (a q)) (n+26) = orbit (2^n*(3^11*d)-1) (n+1) := by
      rw [show n+26=25+(n+1) by omega, orbit_add, first.1]
    _ = (3^n*(3^11*d)-1)/2 := run
    _ = M := low

theorem suffixMeeting {M : Nat} (residue : Residue M) :
    orbit (2187*M+1093) 17=orbit M 17 := by
  rcases residue with h | h | h | h
  · have split : M=3985+131072*(M/131072) := by omega
    rw [split]
    exact (suffix3985 (M/131072)).1.1.trans (suffix3985 (M/131072)).2.1.symm
  · have split : M=23689+131072*(M/131072) := by omega
    rw [split]
    exact (suffix23689 (M/131072)).1.1.trans (suffix23689 (M/131072)).2.1.symm
  · have split : M=84687+131072*(M/131072) := by omega
    rw [split]
    exact (suffix84687 (M/131072)).1.1.trans (suffix84687 (M/131072)).2.1.symm
  · have split : M=28191+131072*(M/131072) := by omega
    rw [split]
    exact (suffix28191 (M/131072)).1.1.trans (suffix28191 (M/131072)).2.1.symm

theorem sameTerminal {q n d M : Nat} (good : Good q n d M) :
    orbit (X (a q)) (n+43)=orbit (Y (a q)) (n+43) := by
  have xcut := xToHigh good
  have ycut := yToLow good
  have residue := good.2.2.2.2
  have xfinal : orbit (X (a q)) (n+43)=orbit (2187*M+1093) 17 := by
    calc
      orbit (X (a q)) (n+43) = orbit (orbit (X (a q)) (n+26)) 17 := by
        rw [show n+43=(n+26)+17 by omega, orbit_add]
      _ = orbit (2187*M+1093) 17 := by rw [xcut]
  have yfinal : orbit (Y (a q)) (n+43)=orbit M 17 := by
    calc
      orbit (Y (a q)) (n+43) = orbit (orbit (Y (a q)) (n+26)) 17 := by
        rw [show n+43=(n+26)+17 by omega, orbit_add]
      _ = orbit M 17 := by rw [ycut]
  exact xfinal.trans ((suffixMeeting residue).trans yfinal.symm)

theorem transferFamily {q n d M : Nat} (good : Good q n d M) : Transfer (a q) := by
  intro hx
  apply (converges_shift (Y (a q)) (n+43)).mp
  exact Eq.mp (congrArg Converges (sameTerminal good))
    ((converges_shift (X (a q)) (n+43)).mpr hx)

theorem transferFamilyH (q H d M : Nat) (three : q%3=0) (large : 18≤H)
    (odd : d%2=1) (entry : 687+729*q=2^H*d)
    (cut : 2*M+1=3^(H-7)*d) (residue : Residue M) : Transfer (a q) := by
  let n := H-18
  have hn : H=18+n := by dsimp [n]; omega
  have hcut : H-7=11+n := by omega
  have good : Good q n d M := by
    refine ⟨three, odd, ?_, ?_, residue⟩
    · rw [← hn]
      exact entry
    · rw [← hcut]
      exact cut
  exact transferFamily good

theorem removedOfH (q H d M : Nat) (three : q%3=0) (large : 18≤H)
    (odd : d%2=1) (entry : 687+729*q=2^H*d)
    (cut : 2*M+1=3^(H-7)*d) (residue : Residue M) : Removed (a q) := by
  let n := H-18
  have hn : H=18+n := by dsimp [n]; omega
  have hcut : H-7=11+n := by omega
  refine ⟨q,n,d,M,rfl,three,odd,?_,?_,residue⟩
  · rw [← hn]
    exact entry
  · rw [← hcut]
    exact cut

theorem sameTerminalH (q H d M : Nat) (three : q%3=0) (large : 18≤H)
    (odd : d%2=1) (entry : 687+729*q=2^H*d)
    (cut : 2*M+1=3^(H-7)*d) (residue : Residue M) :
    orbit (X (a q)) (H+25)=orbit (Y (a q)) (H+25) := by
  let n := H-18
  have hn : H=18+n := by dsimp [n]; omega
  have hcut : H-7=11+n := by omega
  have good : Good q n d M := by
    refine ⟨three,odd,?_,?_,residue⟩
    · rw [← hn]
      exact entry
    · rw [← hcut]
      exact cut
  have clock : H+25=n+43 := by omega
  rw [clock]
  exact sameTerminal good

theorem fresh {q n d M : Nat} (good : Good q n d M) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧
    ¬Base0Direct27.Direct (a q) ∧ ¬Excluded (a q) ∧
    a q%128≠103 ∧ ¬Base0K1FirstCut.Retired (a q) ∧
    ¬Base0K1Q0.Removed (a q) ∧ ¬Base0K1Q3.Removed (a q) ∧
    ¬Base0K1Q6.Removed (a q) ∧ Removed (a q) := by
  have original := good
  obtain ⟨three, _, entry, _, _⟩ := good
  have phase := qPhase3 entry three
  refine ⟨by unfold a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aEligible q,
    by unfold a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aNotDirect q,
    ?_, by unfold a Base0K1FirstCut.a; omega, ?_, ?_, ?_, ?_,
    ⟨q,n,d,M,rfl,original⟩⟩
  · intro hit
    have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a Base0K1FirstCut.a at old
    omega
  · rintro ⟨j,nonzero,eq⟩
    have same : j=q := by
      unfold a Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    exact nonzero three
  · rintro ⟨z,eq⟩
    have same : q=196608*z := by
      unfold a Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    omega
  · rintro ⟨z,eq⟩
    have same : q=Base0K1Q3.q z := by
      rw [Base0K1Q3.a_old_index] at eq
      unfold a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q3.q_phase z
    omega
  · rintro ⟨z,eq⟩
    have same : q=Base0K1Q6.q z := by
      rw [Base0K1Q6.a_old_index] at eq
      unfold a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q6.q_phase z
    omega

theorem witnessGood : Good 127545594681 0 354693369 31416433119121 := by
  unfold Good Residue
  decide +kernel

theorem witnessFresh :
    Removed (a 127545594681) ∧
    ¬Base0K1Q0.Removed (a 127545594681) ∧
    ¬Base0K1Q3.Removed (a 127545594681) ∧
    ¬Base0K1Q6.Removed (a 127545594681) := by
  rcases fresh witnessGood with ⟨_,_,_,_,_,_,_,noQ0,noQ3,noQ6,hit⟩
  exact ⟨hit,noQ0,noQ3,noQ6⟩

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0K1Q6.Remaining0 := by
  intro i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6
  by_cases removed : Removed i
  · obtain ⟨q,n,d,M,eq,good⟩ := removed
    rw [eq]
    exact transferFamily good
  · exact rem i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6 removed

end Base0K1Direct17
