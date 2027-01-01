import CollatzResidualBase0Rank0K1Direct17

namespace Base0K1L15

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a (q : Nat) := Base0K1Direct17.a q
def M (t : Nat) := 3985+32768*t
def e (t : Nat) := 266+2187*t
def R (h δ : Nat) := 3^h*δ
def b (h δ : Nat) := (R h δ-9)/12

def Reserve (q n d t : Nat) : Prop :=
  q%3=0 ∧ d%2=1 ∧ 687+729*q=2^(18+n)*d ∧
  2*M t+1=3^(11+n)*d ∧ t%2=1

def Branch (h δ : Nat) : Prop :=
  R h δ%4=3 ∨
    (R h δ%4=1 ∧ b h δ%4=3 ∧ b h δ%32≠15 ∧
      b h δ%128≠103 ∧ b h δ%128≠127)

def Good (q n d t h δ : Nat) : Prop :=
  Reserve q n d t ∧ 1≤h ∧ δ%2=1 ∧ e t+1=2^h*δ ∧ Branch h δ

def Removed (i : Nat) : Prop :=
  ∃ q n d t h δ, i=a q ∧ Good q n d t h δ

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i →
    ¬Base0K1Q6.Removed i → ¬Base0K1Direct17.Removed i →
    ¬Removed i → Transfer i

theorem high_identity (t : Nat) : 2187*M t+1093=32768*e t := by
  unfold M e
  omega

theorem low15 (t : Nat) :
    Path (M t) 15 (3*e t+2) 8 68815 "OEOEEOEOEOOOEEO" := by
  have book : Path 3985 15 800 8 68815 "OEOEEOEOEOOOEEO" := by
    unfold Path
    decide +kernel
  have lifted := liftAffine (da:=32768) (db:=6561) (z:=1)
    book (by decide) (by decide) t
  rw [show M t=3985+32768*t by rfl,
      show 3*e t+2=800+6561*t by unfold e; omega]
  exact lifted

theorem high15 (t : Nat) :
    Path (2187*M t+1093) 15 (e t) 0 0 "EEEEEEEEEEEEEEE" := by
  have book : Path 8716288 15 266 0 0 "EEEEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  have lifted := liftAffine (da:=71663616) (db:=2187) (z:=2187)
    book (by decide) (by decide) t
  rw [show 2187*M t+1093=8716288+71663616*t by unfold M; omega,
      show e t=266+2187*t by rfl]
  exact lifted

theorem eOdd (t : Nat) (odd : t%2=1) : e t%2=1 := by
  unfold e
  omega

theorem reserveCuts {q n d t : Nat} (reserve : Reserve q n d t) :
    orbit (X (a q)) (n+26)=2187*M t+1093 ∧
    orbit (Y (a q)) (n+26)=M t := by
  rcases reserve with ⟨_,odd,entry,meet,_⟩
  have atCut : 686+729*q=2^(18+n)*d-1 := by omega
  have xrun := Base0K1Direct17.oddRunThenEven (18+n) d odd
  rw [← atCut] at xrun
  have powers : 3^(18+n)*d=2187*(2*M t+1) := by
    calc
      3^(18+n)*d = 3^7*(3^(11+n)*d) := by
        rw [show 18+n=7+(11+n) by omega, Nat.pow_add]
        ac_rfl
      _ = 2187*(2*M t+1) := by rw [meet]
  have high : (3^(18+n)*d-1)/2=2187*M t+1093 := by omega
  have oddC : (3^11*d)%2=1 := by
    rw [Nat.mul_mod]
    simp [odd]
  have yrun := Base0K1Direct17.oddRunThenEven n (3^11*d) oddC
  have same : 3^n*(3^11*d)=2*M t+1 := by
    calc
      3^n*(3^11*d) = 3^(11+n)*d := by rw [Nat.pow_add]; ac_rfl
      _ = 2*M t+1 := meet.symm
  have low : (3^n*(3^11*d)-1)/2=M t := by omega
  have xp : Path (X (a q)) 7 (686+729*q) 2 67 "OEEEEEO" :=
    Base0K1Direct17.xPrefix q
  have yp : Path (Y (a q)) 25 (2^n*3^11*d-1) 11 634939
      "OOOOOOEEOEEOOEEOEEOEEEEEE" := Base0K1Direct17.yPrefix entry
  have yc : 2^n*3^11*d-1=2^n*(3^11*d)-1 := by ac_rfl
  rw [yc] at yp
  constructor
  · calc
      orbit (X (a q)) (n+26) = orbit (686+729*q) ((18+n)+1) := by
        rw [show n+26=7+((18+n)+1) by omega, orbit_add,
            xp.1]
      _ = (3^(18+n)*d-1)/2 := xrun
      _ = 2187*M t+1093 := high
  · calc
      orbit (Y (a q)) (n+26) = orbit (2^n*(3^11*d)-1) (n+1) := by
        rw [show n+26=25+(n+1) by omega, orbit_add, yp.1]
      _ = (3^n*(3^11*d)-1)/2 := yrun
      _ = M t := low

theorem physicalRuns {t h δ : Nat} (entry : e t+1=2^h*δ) (odd : δ%2=1) :
    Path (e t) h (R h δ-1) h (Base0Direct27.oddCost h)
      (Base0Direct27.oddWord h) ∧
    Path (3*e t+2) h (3*R h δ-1) h (Base0Direct27.oddCost h)
      (Base0Direct27.oddWord h) := by
  have pos : 0<δ := by omega
  have first := Base0Direct27.oddPrefix h δ pos
  have xentry : e t=2^h*δ-1 := by omega
  rw [← xentry] at first
  have second := Base0Direct27.oddPrefix h (3*δ) (by omega)
  have yentry : 3*e t+2=2^h*(3*δ)-1 := by
    rw [show 2^h*(3*δ)=3*(2^h*δ) by ac_rfl]
    omega
  rw [← yentry] at second
  have r1 : 3^h*δ=R h δ := rfl
  have r2 : 3^h*(3*δ)=3*R h δ := by unfold R; ac_rfl
  rw [r1] at first
  rw [r2] at second
  exact ⟨first,second⟩

theorem runCuts {q n d t h δ : Nat} (reserve : Reserve q n d t)
    (entry : e t+1=2^h*δ) (odd : δ%2=1) :
    orbit (X (a q)) (n+h+41)=R h δ-1 ∧
    orbit (Y (a q)) (n+h+41)=3*R h δ-1 := by
  obtain ⟨xcut,ycut⟩ := reserveCuts reserve
  obtain ⟨xrun,yrun⟩ := physicalRuns entry odd
  constructor
  · calc
      orbit (X (a q)) (n+h+41) = orbit (orbit (X (a q)) (n+26)) (15+h) := by
        rw [show n+h+41=(n+26)+(15+h) by omega, orbit_add]
      _ = orbit (2187*M t+1093) (15+h) := by rw [xcut]
      _ = orbit (orbit (2187*M t+1093) 15) h := by rw [orbit_add]
      _ = orbit (e t) h := by rw [(high15 t).1]
      _ = R h δ-1 := xrun.1
  · calc
      orbit (Y (a q)) (n+h+41) = orbit (orbit (Y (a q)) (n+26)) (15+h) := by
        rw [show n+h+41=(n+26)+(15+h) by omega, orbit_add]
      _ = orbit (M t) (15+h) := by rw [ycut]
      _ = orbit (orbit (M t) 15) h := by rw [orbit_add]
      _ = orbit (3*e t+2) h := by rw [(low15 t).1]
      _ = 3*R h δ-1 := yrun.1

theorem directEO (k : Nat) : Path (2+4*k) 2 (2+3*k) 1 2 "EO" := by
  have book : Path 2 2 2 1 2 "EO" := by unfold Path; decide +kernel
  exact liftAffine (da:=4) (db:=3) (z:=1) book (by decide) (by decide) k

theorem directEE (k : Nat) : Path (8+12*k) 2 (2+3*k) 0 0 "EE" := by
  have book : Path 8 2 2 0 0 "EE" := by unfold Path; decide +kernel
  exact liftAffine (da:=12) (db:=3) (z:=3) book (by decide) (by decide) k

theorem returnEE (v : Nat) : Path (8+12*v) 2 (X v) 0 0 "EE" := by
  have book : Path 8 2 2 0 0 "EE" := by unfold Path; decide +kernel
  have lifted := liftAffine (da:=12) (db:=3) (z:=3)
    book (by decide) (by decide) v
  rw [show X v=2+3*v by unfold X; omega]
  exact lifted

theorem returnEO (v : Nat) : Path (26+36*v) 2 (Y v) 1 2 "EO" := by
  have book : Path 26 2 20 1 2 "EO" := by unfold Path; decide +kernel
  have lifted := liftAffine (da:=36) (db:=27) (z:=9)
    book (by decide) (by decide) v
  rw [show Y v=20+27*v by unfold Y; omega]
  exact lifted

theorem sameDirect {q n d t h δ : Nat} (reserve : Reserve q n d t)
    (entry : e t+1=2^h*δ) (odd : δ%2=1) (phase : R h δ%4=3) :
    orbit (X (a q)) (n+h+43)=orbit (Y (a q)) (n+h+43) := by
  obtain ⟨xcut,ycut⟩ := runCuts reserve entry odd
  let k := (R h δ-3)/4
  have split : R h δ=3+4*k := by dsimp [k]; omega
  have xend : orbit (R h δ-1) 2=2+3*k := by
    rw [show R h δ-1=2+4*k by omega]
    exact (directEO k).1
  have yend : orbit (3*R h δ-1) 2=2+3*k := by
    rw [show 3*R h δ-1=8+12*k by omega]
    exact (directEE k).1
  calc
    orbit (X (a q)) (n+h+43) = orbit (R h δ-1) 2 := by
      rw [show n+h+43=(n+h+41)+2 by omega, orbit_add, xcut]
    _ = 2+3*k := xend
    _ = orbit (3*R h δ-1) 2 := yend.symm
    _ = orbit (Y (a q)) (n+h+43) := by
      rw [show n+h+43=(n+h+41)+2 by omega, orbit_add, ycut]

theorem transferDirect {q n d t h δ : Nat} (reserve : Reserve q n d t)
    (entry : e t+1=2^h*δ) (odd : δ%2=1) (phase : R h δ%4=3) :
    Transfer (a q) := by
  intro hx
  apply (converges_shift (Y (a q)) (n+h+43)).mp
  exact Eq.mp (congrArg Converges (sameDirect reserve entry odd phase))
    ((converges_shift (X (a q)) (n+h+43)).mpr hx)

theorem twoPowModThree (h : Nat) : 2^h%3=1 ∨ 2^h%3=2 := by
  induction h with
  | zero => left; decide
  | succ h ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with one | two
    · rw [one]
      right
      decide
    · rw [two]
      left
      decide

theorem bEquation {t h δ : Nat} (large : 1≤h)
    (entry : e t+1=2^h*δ) (phase : R h δ%4=1) :
    R h δ=12*b h δ+9 ∧ b h δ%3=0 := by
  have e3 : (e t+1)%3=0 := by unfold e; omega
  have prod0 : (2^h*δ)%3=0 := by rw [← entry]; exact e3
  rw [Nat.mul_mod] at prod0
  have d3 : δ%3=0 := by
    rcases twoPowModThree h with one | two
    · rw [one] at prod0
      omega
    · rw [two] at prod0
      omega
  let k := h-1
  have hk : h=k+1 := by dsimp [k]; omega
  have dEq : δ=3*(δ/3) := by omega
  have r9 : R h δ=9*(3^k*(δ/3)) := by
    calc
      R h δ = (3*3^k)*δ := by unfold R; rw [hk, Nat.pow_succ]; ac_rfl
      _ = (3*3^k)*(3*(δ/3)) := congrArg (fun x => (3*3^k)*x) dEq
      _ = 9*(3^k*(δ/3)) := by rw [show (9:Nat)=3*3 by decide]; ac_rfl
  unfold b
  omega

theorem removed_phase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨q,_,_,_,_,_,rfl,_⟩
  unfold a Base0K1Direct17.a Base0K1FirstCut.a
  omega

theorem direct17_phase {i : Nat} (hit : Base0K1Direct17.Removed i) :
    i%32=17 := by
  rcases hit with ⟨q,_,_,_,rfl,_⟩
  unfold Base0K1Direct17.a Base0K1FirstCut.a
  omega

theorem bEligible {h δ : Nat} (three : b h δ%3=0)
    (phase : b h δ%4=3) (no127 : b h δ%128≠127) :
    Eligible0 (b h δ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v,eq⟩
    omega
  · rintro ⟨v,eq⟩
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,_,_,entry,_,_⟩) <;> omega

theorem source_transfer (rem : Remaining0) {t h δ : Nat}
    (large : 1≤h) (entry : e t+1=2^h*δ) (rphase : R h δ%4=1)
    (phase : b h δ%4=3) (no15 : b h δ%32≠15)
    (no103 : b h δ%128≠103) (no127 : b h δ%128≠127) :
    Transfer (b h δ) := by
  have three := (bEquation large entry rphase).2
  by_cases direct : Base0Direct27.Direct (b h δ)
  · exact Base0Direct27.transfer _ direct
  · refine rem (b h δ) (by omega) (bEligible three phase no127)
      no15 direct ?_ no103 ?_ ?_ ?_ ?_ ?_ ?_
    · intro hit
      have mod64 := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      omega
    · intro hit
      have mod32 := Base0K1FirstCut.retired_phase hit
      omega
    · intro hit
      have mod32 := Base0K1Q0.removed_phase hit
      omega
    · intro hit
      have mod32 := Base0K1Q3.removed_phase hit
      omega
    · intro hit
      have mod32 := Base0K1Q6.removed_phase hit
      omega
    · intro hit
      have mod32 := direct17_phase hit
      omega
    · intro hit
      have mod32 := removed_phase hit
      omega

theorem returnCuts {q n d t h δ : Nat} (reserve : Reserve q n d t)
    (large : 1≤h) (entry : e t+1=2^h*δ) (odd : δ%2=1)
    (phase : R h δ%4=1) :
    orbit (X (a q)) (n+h+43)=X (b h δ) ∧
    orbit (Y (a q)) (n+h+43)=Y (b h δ) := by
  obtain ⟨xcut,ycut⟩ := runCuts reserve entry odd
  have eqR := (bEquation large entry phase).1
  constructor
  · calc
      orbit (X (a q)) (n+h+43) = orbit (R h δ-1) 2 := by
        rw [show n+h+43=(n+h+41)+2 by omega, orbit_add, xcut]
      _ = orbit (8+12*b h δ) 2 := by
        rw [show R h δ-1=8+12*b h δ by omega]
      _ = X (b h δ) := (returnEE (b h δ)).1
  · calc
      orbit (Y (a q)) (n+h+43) = orbit (3*R h δ-1) 2 := by
        rw [show n+h+43=(n+h+41)+2 by omega, orbit_add, ycut]
      _ = orbit (26+36*b h δ) 2 := by
        rw [show 3*R h δ-1=26+36*b h δ by omega]
      _ = Y (b h δ) := (returnEO (b h δ)).1

theorem transferReturn (rem : Remaining0) {q n d t h δ : Nat}
    (reserve : Reserve q n d t) (large : 1≤h)
    (entry : e t+1=2^h*δ) (odd : δ%2=1)
    (rphase : R h δ%4=1) (phase : b h δ%4=3)
    (no15 : b h δ%32≠15) (no103 : b h δ%128≠103)
    (no127 : b h δ%128≠127) : Transfer (a q) := by
  intro hx
  obtain ⟨xcut,ycut⟩ := returnCuts reserve large entry odd rphase
  have hxcut : Converges (orbit (X (a q)) (n+h+43)) :=
    (converges_shift (X (a q)) (n+h+43)).mpr hx
  have hbX : Converges (X (b h δ)) :=
    Eq.mp (congrArg Converges xcut) hxcut
  have hbY : Converges (Y (b h δ)) :=
    (source_transfer rem large entry rphase phase no15 no103 no127) hbX
  have hycut : Converges (orbit (Y (a q)) (n+h+43)) :=
    Eq.mp (congrArg Converges ycut.symm) hbY
  exact (converges_shift (Y (a q)) (n+h+43)).mp hycut

theorem uniqueOddPow : ∀ n m d v : Nat,
    d%2=1 → v%2=1 → 2^n*d=2^m*v → n=m := by
  intro n
  induction n with
  | zero =>
    intro m d v oddD oddV eq
    cases m with
    | zero => rfl
    | succ m =>
      have fact : 2^(m+1)*v=2*(2^m*v) := by rw [Nat.pow_succ]; ac_rfl
      rw [Nat.pow_zero, Nat.one_mul, fact] at eq
      omega
  | succ n ih =>
    intro m d v oddD oddV eq
    cases m with
    | zero =>
      have fact : 2^(n+1)*d=2*(2^n*d) := by rw [Nat.pow_succ]; ac_rfl
      rw [Nat.pow_zero, Nat.one_mul, fact] at eq
      omega
    | succ m =>
      have factL : 2^(n+1)*d=2*(2^n*d) := by rw [Nat.pow_succ]; ac_rfl
      have factR : 2^(m+1)*v=2*(2^m*v) := by rw [Nat.pow_succ]; ac_rfl
      rw [factL,factR] at eq
      have reduced : 2^n*d=2^m*v := by omega
      exact congrArg Nat.succ (ih m d v oddD oddV reduced)

theorem reserveUniqueM {q n d t m v W : Nat}
    (reserve : Reserve q n d t) (other : Base0K1Direct17.Good q m v W) :
    M t=W := by
  rcases reserve with ⟨_,odd,entry,meet,_⟩
  rcases other with ⟨_,oddV,entryV,meetV,_⟩
  have p1 : 2^(18+n)=262144*2^n := by rw [Nat.pow_add]
  have p2 : 2^(18+m)=262144*2^m := by rw [Nat.pow_add]
  have equal : 2^n*d=2^m*v := by
    rw [p1] at entry
    rw [p2] at entryV
    have a1 : 687+729*q=262144*(2^n*d) := by
      simpa only [Nat.mul_assoc] using entry
    have a2 : 687+729*q=262144*(2^m*v) := by
      simpa only [Nat.mul_assoc] using entryV
    omega
  have sameClock := uniqueOddPow n m d v odd oddV equal
  subst m
  have sameD : d=v := Nat.mul_left_cancel (Nat.pow_pos (by decide)) equal
  subst v
  omega

theorem noDirect17 {q n d t : Nat} (reserve : Reserve q n d t) :
    ¬Base0K1Direct17.Removed (a q) := by
  intro hit
  rcases hit with ⟨q',m,v,W,eq,other⟩
  have sameQ : q=q' := by
    unfold a Base0K1Direct17.a Base0K1FirstCut.a at eq
    omega
  subst q'
  have sameM := reserveUniqueM reserve other
  have oddT := reserve.2.2.2.2
  have residue := other.2.2.2.2
  unfold Base0K1Direct17.Residue at residue
  rcases residue with r | r | r | r <;> unfold M at sameM <;> omega

theorem transferFamily (rem : Remaining0) {q n d t h δ : Nat}
    (good : Good q n d t h δ) : Transfer (a q) := by
  rcases good with ⟨reserve,large,odd,entry,branch⟩
  rcases branch with direct | ⟨rphase,phase,no15,no103,no127⟩
  · exact transferDirect reserve entry odd direct
  · exact transferReturn rem reserve large entry odd rphase phase no15 no103 no127

theorem fresh {q n d t h δ : Nat} (good : Good q n d t h δ) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧
    ¬Base0Direct27.Direct (a q) ∧ ¬Excluded (a q) ∧
    a q%128≠103 ∧ ¬Base0K1FirstCut.Retired (a q) ∧
    ¬Base0K1Q0.Removed (a q) ∧ ¬Base0K1Q3.Removed (a q) ∧
    ¬Base0K1Q6.Removed (a q) ∧ ¬Base0K1Direct17.Removed (a q) ∧
    Removed (a q) := by
  have original := good
  rcases good with ⟨reserve,_,_,_,_⟩
  obtain ⟨three,_,entry,_,_⟩ := reserve
  have phase := Base0K1Direct17.qPhase3 entry three
  refine ⟨by unfold a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aEligible q,
    by unfold a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aNotDirect q,
    ?_, by unfold a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    ?_, ?_, ?_, ?_, noDirect17 original.1,
    ⟨q,n,d,t,h,δ,rfl,original⟩⟩
  · intro hit
    have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a Base0K1Direct17.a Base0K1FirstCut.a at old
    omega
  · rintro ⟨v,nonzero,eq⟩
    have same : v=q := by
      unfold a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    exact nonzero three
  · rintro ⟨v,eq⟩
    have same : q=196608*v := by
      unfold a Base0K1Direct17.a Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    omega
  · rintro ⟨v,eq⟩
    have same : q=Base0K1Q3.q v := by
      rw [Base0K1Q3.a_old_index] at eq
      unfold a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q3.q_phase v
    omega
  · rintro ⟨v,eq⟩
    have same : q=Base0K1Q6.q v := by
      rw [Base0K1Q6.a_old_index] at eq
      unfold a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q6.q_phase v
    omega

theorem restore (rem : Remaining0) :
    CollatzResidualBase0Rank0K1Direct17.Remaining0 := by
  intro i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6 noDirect17
  by_cases removed : Removed i
  · obtain ⟨q,n,d,t,h,δ,eq,good⟩ := removed
    rw [eq]
    exact transferFamily rem good
  · exact rem i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6
      noDirect17 removed

end Base0K1L15
