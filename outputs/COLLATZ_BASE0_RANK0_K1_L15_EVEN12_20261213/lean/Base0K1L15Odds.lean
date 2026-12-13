import CollatzResidualBase0Rank0K1L15

namespace Base0K1L15Odds

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals TerrasClock
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a (q : Nat) := Base0K1L15.a q

def Good (q n d t h δ : Nat) : Prop :=
  Base0K1L15.Reserve q n d t ∧ 1≤h ∧ δ%2=1 ∧
  Base0K1L15.e t+1=2^h*δ ∧
  Base0K1L15.R h δ%4=1 ∧ Base0K1L15.b h δ%4=1 ∧
  Base0K1L15.b h δ%32≠13 ∧ Base0K1L15.b h δ%32≠15 ∧
  Base0K1L15.b h δ%128≠103 ∧ Base0K1L15.b h δ%128≠127

def Removed (i : Nat) : Prop := ∃ q n d t h δ, i=a q ∧ Good q n d t h δ

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i →
    ¬Base0K1Q6.Removed i → ¬Base0K1Direct17.Removed i →
    ¬Base0K1L15.Removed i → ¬Removed i → Transfer i

theorem removed_phase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨q,_,_,_,_,_,rfl,_⟩
  unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

theorem controlGood : Good 44090830836537 0 122612822265 331428430569
    1 362416988827335 := by
  unfold Good Base0K1L15.Reserve Base0K1L15.M Base0K1L15.e
    Base0K1L15.R Base0K1L15.b
  decide +kernel

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

theorem firstCutAuxTransfer (rem : Remaining0) (j : Nat) (nonzero : j%3≠0) :
    Transfer (Base0K1FirstCut.b j) := by
  let c := Base0K1FirstCut.b j
  by_cases direct : Base0Direct27.Direct c
  · exact Base0Direct27.transfer _ direct
  · refine rem c (by unfold c Base0K1FirstCut.b; omega)
      (Base0K1FirstCut.bEligible j nonzero)
      (by unfold c Base0K1FirstCut.b; omega) direct ?_
      (by unfold c Base0K1FirstCut.b; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hit
      have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      unfold c Base0K1FirstCut.b at ph
      omega
    · intro hit
      have ph := Base0K1FirstCut.retired_phase hit
      unfold c Base0K1FirstCut.b at ph
      omega
    · intro hit
      have ph := Base0K1Q0.removed_phase hit
      unfold c Base0K1FirstCut.b at ph
      omega
    · intro hit
      have ph := Base0K1Q3.removed_phase hit
      unfold c Base0K1FirstCut.b at ph
      omega
    · intro hit
      have ph := Base0K1Q6.removed_phase hit
      unfold c Base0K1FirstCut.b at ph
      omega
    · intro hit
      have ph := Base0K1L15.direct17_phase hit
      unfold c Base0K1FirstCut.b at ph
      omega
    · intro hit
      have ph := Base0K1L15.removed_phase hit
      unfold c Base0K1FirstCut.b at ph
      omega
    · intro hit
      have ph := removed_phase hit
      unfold c Base0K1FirstCut.b at ph
      omega

theorem firstCutTransfer (rem : Remaining0) (j : Nat) (nonzero : j%3≠0) :
    Transfer (Base0K1FirstCut.a j) := by
  intro hx
  have hcX : Converges (X (Base0K1FirstCut.b j)) :=
    (pathConv (Base0K1FirstCut.bX j)).mpr
      ((pathConv (Base0K1FirstCut.aX j)).mp hx)
  have hcY : Converges (Y (Base0K1FirstCut.b j)) :=
    (firstCutAuxTransfer rem j nonzero) hcX
  exact (pathConv (Base0K1FirstCut.bY j)).mp hcY

theorem deltaDivThree {t h δ : Nat} (entry : Base0K1L15.e t+1=2^h*δ) :
    δ%3=0 := by
  have e3 : (Base0K1L15.e t+1)%3=0 := by unfold Base0K1L15.e; omega
  have prod0 : (2^h*δ)%3=0 := by rw [← entry]; exact e3
  rw [Nat.mul_mod] at prod0
  rcases Base0K1L15.twoPowModThree h with one | two
  · rw [one] at prod0
    omega
  · rw [two] at prod0
    omega

theorem bHighPhase {t h δ : Nat} (large : 2≤h)
    (entry : Base0K1L15.e t+1=2^h*δ)
    (phase : Base0K1L15.R h δ%4=1) :
    Base0K1L15.b h δ%9=6 := by
  have d3 := deltaDivThree entry
  let k := h-2
  have hk : h=2+k := by dsimp [k]; omega
  have dEq : δ=3*(δ/3) := by omega
  have r27 : Base0K1L15.R h δ=27*(3^k*(δ/3)) := by
    calc
      Base0K1L15.R h δ = (9*3^k)*δ := by
        unfold Base0K1L15.R
        rw [hk,Nat.pow_add]
      _ = (9*3^k)*(3*(δ/3)) := congrArg (fun x => (9*3^k)*x) dEq
      _ = 27*(3^k*(δ/3)) := by rw [show (27:Nat)=9*3 by decide]; ac_rfl
  have eqR := (Base0K1L15.bEquation (by omega) entry phase).1
  omega

theorem bLowPhase {t δ : Nat} (oddT : t%2=1)
    (entry : Base0K1L15.e t+1=2^1*δ)
    (phase : Base0K1L15.R 1 δ%4=1) :
    Base0K1L15.b 1 δ%81=63 := by
  have d81 : δ%81=12 := by
    unfold Base0K1L15.e at entry
    omega
  have eqR := (Base0K1L15.bEquation (by decide) entry phase).1
  have r3 : Base0K1L15.R 1 δ=3*δ := by unfold Base0K1L15.R; rfl
  omega

theorem firstCutNonzero {t h δ j : Nat} (oddT : t%2=1) (large : 1≤h)
    (entry : Base0K1L15.e t+1=2^h*δ)
    (phase : Base0K1L15.R h δ%4=1)
    (hit : Base0K1L15.b h δ=Base0K1FirstCut.a j) : j%3≠0 := by
  cases h with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have ph := bLowPhase oddT entry phase
      unfold Base0K1FirstCut.a at hit
      change Base0K1L15.b 1 δ=3249+3456*j at hit
      omega
    | succ k =>
      have ph := bHighPhase (by omega) entry phase
      unfold Base0K1FirstCut.a at hit
      omega

theorem bEligibleNoNeighbor {h δ : Nat} (three : Base0K1L15.b h δ%3=0)
    (no127 : Base0K1L15.b h δ%128≠127)
    (noNeighbor : ¬Fusion701Pruned.NeighborGuard (Base0K1L15.b h δ)) :
    Eligible0 (Base0K1L15.b h δ) := by
  refine ⟨?_, ?_, noNeighbor⟩
  · rintro ⟨v,eq⟩
    omega
  · rintro ⟨v,eq⟩
    omega

theorem outsideNoFirst (rem : Remaining0) {h δ : Nat}
    (three : Base0K1L15.b h δ%3=0)
    (odd : Base0K1L15.b h δ%4=1)
    (no13 : Base0K1L15.b h δ%32≠13)
    (no15 : Base0K1L15.b h δ%32≠15)
    (no103 : Base0K1L15.b h δ%128≠103)
    (no127 : Base0K1L15.b h δ%128≠127)
    (direct : ¬Base0Direct27.Direct (Base0K1L15.b h δ))
    (neighbor : ¬Fusion701Pruned.NeighborGuard (Base0K1L15.b h δ))
    (noFirst : ¬∃ j, Base0K1L15.b h δ=Base0K1FirstCut.a j) :
    Transfer (Base0K1L15.b h δ) := by
  let v := Base0K1L15.b h δ
  refine rem v (by dsimp [v]; omega) (bEligibleNoNeighbor three no127 neighbor)
    no15 direct ?_ no103 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hit
    have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    dsimp [v] at ph
    omega
  · rintro ⟨j,_,eq⟩
    exact noFirst ⟨j,eq⟩
  · rintro ⟨j,eq⟩
    rw [Base0K1Q0.a_old_index] at eq
    exact noFirst ⟨196608*j,eq⟩
  · rintro ⟨j,eq⟩
    rw [Base0K1Q3.a_old_index] at eq
    exact noFirst ⟨Base0K1Q3.q j,eq⟩
  · rintro ⟨j,eq⟩
    rw [Base0K1Q6.a_old_index] at eq
    exact noFirst ⟨Base0K1Q6.q j,eq⟩
  · rintro ⟨j,n,d,M,eq,_⟩
    exact noFirst ⟨j,eq⟩
  · rintro ⟨j,n,d,t,k,u,eq,_⟩
    exact noFirst ⟨j,eq⟩
  · rintro ⟨j,n,d,t,k,u,eq,_⟩
    exact noFirst ⟨j,eq⟩

theorem sourceTransfer (rem : Remaining0) {t h δ : Nat}
    (oddT : t%2=1) (large : 1≤h)
    (entry : Base0K1L15.e t+1=2^h*δ)
    (rphase : Base0K1L15.R h δ%4=1)
    (odd : Base0K1L15.b h δ%4=1)
    (no13 : Base0K1L15.b h δ%32≠13)
    (no15 : Base0K1L15.b h δ%32≠15)
    (no103 : Base0K1L15.b h δ%128≠103)
    (no127 : Base0K1L15.b h δ%128≠127) :
    Transfer (Base0K1L15.b h δ) := by
  let v := Base0K1L15.b h δ
  have three := (Base0K1L15.bEquation large entry rphase).2
  by_cases neighbor : Fusion701Pruned.NeighborGuard v
  · rcases neighbor with ⟨c,k,u,eq,_,_⟩ | ⟨c,k,u,eq,book,phase⟩
    · dsimp [v] at eq
      omega
    · dsimp [v] at eq
      rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable
        c k u book phase).mp
  · by_cases direct : Base0Direct27.Direct v
    · exact Base0Direct27.transfer _ direct
    · by_cases first : ∃ j, v=Base0K1FirstCut.a j
      · rcases first with ⟨j,eq⟩
        have nonzero := firstCutNonzero oddT large entry rphase eq
        change Transfer v
        rw [eq]
        exact firstCutTransfer rem j nonzero
      · exact outsideNoFirst rem three odd no13 no15 no103 no127 direct neighbor first

theorem transferFamily (rem : Remaining0) {q n d t h δ : Nat}
    (good : Good q n d t h δ) : Transfer (a q) := by
  rcases good with ⟨reserve,large,oddDelta,entry,rphase,oddB,no13,no15,no103,no127⟩
  have oddT := reserve.2.2.2.2
  obtain ⟨xcut,ycut⟩ := Base0K1L15.returnCuts reserve large entry oddDelta rphase
  intro hx
  have hxcut : Converges (orbit (X (a q)) (n+h+43)) :=
    (converges_shift (X (a q)) (n+h+43)).mpr hx
  have hbX : Converges (X (Base0K1L15.b h δ)) :=
    Eq.mp (congrArg Converges xcut) hxcut
  have hbY : Converges (Y (Base0K1L15.b h δ)) :=
    (sourceTransfer rem oddT large entry rphase oddB no13 no15 no103 no127) hbX
  have hycut : Converges (orbit (Y (a q)) (n+h+43)) :=
    Eq.mp (congrArg Converges ycut.symm) hbY
  exact (converges_shift (Y (a q)) (n+h+43)).mp hycut

theorem uniqueReserve {q n d t m v s : Nat}
    (left : Base0K1L15.Reserve q n d t)
    (right : Base0K1L15.Reserve q m v s) :
    n=m ∧ d=v ∧ t=s := by
  rcases left with ⟨_,odd,entry,meet,_⟩
  rcases right with ⟨_,oddV,entryV,meetV,_⟩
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
  have clock := Base0K1L15.uniqueOddPow n m d v odd oddV equal
  have sameD : d=v := by
    rw [clock] at equal
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) equal
  have sameT : t=s := by
    rw [clock,sameD] at meet
    unfold Base0K1L15.M at meet meetV
    omega
  exact ⟨clock,sameD,sameT⟩

theorem noOldL15 {q n d t h δ : Nat} (good : Good q n d t h δ) :
    ¬Base0K1L15.Removed (a q) := by
  intro hit
  rcases hit with ⟨q',m,v,s,k,u,eq,oldGood⟩
  have qeq : q=q' := by
    unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
    omega
  subst q'
  rcases good with ⟨reserve,_,odd,entry,rphase,oddB,_,_,_,_⟩
  rcases oldGood with ⟨oldReserve,_,oldOdd,oldEntry,oldBranch⟩
  obtain ⟨_,_,sameT⟩ := uniqueReserve reserve oldReserve
  have equalPow : 2^h*δ=2^k*u := by
    calc
      2^h*δ = Base0K1L15.e t+1 := entry.symm
      _ = Base0K1L15.e s+1 := by rw [sameT]
      _ = 2^k*u := oldEntry
  have sameH := Base0K1L15.uniqueOddPow h k δ u odd oldOdd equalPow
  have sameDelta : δ=u := by
    rw [sameH] at equalPow
    exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) equalPow
  have sameR : Base0K1L15.R h δ=Base0K1L15.R k u := by
    rw [sameH,sameDelta]
  have sameB : Base0K1L15.b h δ=Base0K1L15.b k u := by
    rw [sameH,sameDelta]
  rcases oldBranch with direct | ⟨_,oldB,_,_,_⟩ <;> omega

theorem fresh {q n d t h δ : Nat} (good : Good q n d t h δ) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧
    ¬Base0Direct27.Direct (a q) ∧ ¬Excluded (a q) ∧
    a q%128≠103 ∧ ¬Base0K1FirstCut.Retired (a q) ∧
    ¬Base0K1Q0.Removed (a q) ∧ ¬Base0K1Q3.Removed (a q) ∧
    ¬Base0K1Q6.Removed (a q) ∧ ¬Base0K1Direct17.Removed (a q) ∧
    ¬Base0K1L15.Removed (a q) ∧ Removed (a q) := by
  have original := good
  rcases good with ⟨reserve,_,_,_,_,_,_,_,_,_⟩
  obtain ⟨three,_,entry,_,_⟩ := reserve
  have phase := Base0K1Direct17.qPhase3 entry three
  refine ⟨by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aEligible q,
    by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aNotDirect q,
    ?_, by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    ?_, ?_, ?_, ?_, Base0K1L15.noDirect17 original.1,
    noOldL15 original, ⟨q,n,d,t,h,δ,rfl,original⟩⟩
  · intro hit
    have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at old
    omega
  · rintro ⟨v,nonzero,eq⟩
    have same : v=q := by
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    exact nonzero three
  · rintro ⟨v,eq⟩
    have same : q=196608*v := by
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    omega
  · rintro ⟨v,eq⟩
    have same : q=Base0K1Q3.q v := by
      rw [Base0K1Q3.a_old_index] at eq
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q3.q_phase v
    omega
  · rintro ⟨v,eq⟩
    have same : q=Base0K1Q6.q v := by
      rw [Base0K1Q6.a_old_index] at eq
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q6.q_phase v
    omega

theorem controlIndex : a 44090830836537=152377911371075121 := by decide

theorem controlAux :
    Base0K1L15.b 1 362416988827335=90604247206833 ∧
    Base0K1FirstCut.a 26216506714=90604247206833 ∧
    26216506714%3=1 := by
  decide

theorem controlFresh :
    Removed 152377911371075121 ∧
    ¬Base0K1L15.Removed 152377911371075121 := by
  rcases fresh controlGood with ⟨_,_,_,_,_,_,_,_,_,_,_,old,hit⟩
  rw [controlIndex] at old hit
  exact ⟨hit,old⟩

theorem controlTransfer (rem : Remaining0) : Transfer 152377911371075121 := by
  rw [← controlIndex]
  exact transferFamily rem controlGood

theorem restore (rem : Remaining0) :
    CollatzResidualBase0Rank0K1L15.Remaining0 := by
  intro i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15
  by_cases removed : Removed i
  · obtain ⟨q,n,d,t,h,δ,eq,good⟩ := removed
    rw [eq]
    exact transferFamily rem good
  · exact rem i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 removed

end Base0K1L15Odds
