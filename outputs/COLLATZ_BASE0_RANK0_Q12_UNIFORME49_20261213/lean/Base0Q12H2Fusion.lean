import Base0Q12H2Prefix

namespace Base0Q12H2Fusion

open CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open Base0Q12H2Prefix
open Base0Q12H3Even (CleanOdd)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private theorem fromPath {x k y o B : Nat} {w : String}
    (p : Path x k y o B w) : Base0Direct27.Book x k y o B :=
  ⟨p.1,p.2.1,p.2.2.1⟩

private theorem composeBook {x y z k l o p B C : Nat}
    (left : Base0Direct27.Book x k y o B)
    (right : Base0Direct27.Book y l z p C) :
    Base0Direct27.Book x (k+l) z (o+p) (3^p*B+2^k*C) := by
  obtain ⟨hx,hxo,hxB⟩ := left
  obtain ⟨hy,hyo,hyB⟩ := right
  exact ⟨by rw [orbit_add,hx,hy],
    by rw [oddCount_add,hx,hxo,hyo],
    by rw [additive_add,hx,hyo,hxB,hyB]⟩

private theorem bookConv {x y k o B : Nat}
    (p : Base0Direct27.Book x k y o B) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y :=
  bookConv (fromPath p)

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

theorem carryG (clean : CleanOdd) (j : Nat)
    (hx : Converges (X (a j))) : Converges (Y (g j)) := by
  have hbx := (meeting (ax j) (bx j)).mp hx
  have hby := paidB clean j hbx
  have hcx := (meeting (byp j) (cx j)).mp hby
  have hcy := paidC clean j hcx
  have hgx := (meeting (cy j) (gx j)).mp hcy
  exact paidG clean j hgx

private theorem gPrefix (j : Nat) :
    Base0Direct27.Book (Y (g j)) 6 ((t j-1)/2) 3 23 := by
  have p := fromPath (gy j)
  have eq : 738578176637708601509+2954312706550833698643*j=(t j-1)/2 := by
    unfold t
    omega
  rw [eq] at p
  exact p

private theorem aPrefix (j : Nat) :
    Base0Direct27.Book (Y (a j)) 62 (t j) 38 5927484912834604697 :=
  fromPath (ay j)

private theorem eoTail (m : Nat) :
    Path (2+4*m) 2 (2+3*m) 1 2 "EO" := by
  have p : Path 2 2 2 1 2 "EO" := by unfold Path; decide +kernel
  exact liftAffine (z:=1) p (by decide) (by decide) m

private theorem eeTail (m : Nat) :
    Path (8+12*m) 2 (2+3*m) 0 0 "EE" := by
  have p : Path 8 2 2 0 0 "EE" := by unfold Path; decide +kernel
  exact liftAffine (z:=3) p (by decide) (by decide) m

private theorem eoAux (i : Nat) :
    Path (26+36*i) 2 (Y i) 1 2 "EO" := by
  have p : Path 26 2 20 1 2 "EO" := by unfold Path; decide +kernel
  have q : Path (26+36*i) 2 (20+27*i) 1 2 "EO" :=
    liftAffine (z:=9) p (by decide) (by decide) i
  rw [show 20+27*i=Y i by unfold Y; omega] at q
  exact q

private theorem eeAux (i : Nat) :
    Path (8+12*i) 2 (X i) 0 0 "EE" := by
  have p : Path 8 2 2 0 0 "EE" := by unfold Path; decide +kernel
  have q : Path (8+12*i) 2 (2+3*i) 0 0 "EE" :=
    liftAffine (z:=3) p (by decide) (by decide) i
  rw [show 2+3*i=X i by unfold X; omega] at q
  exact q

private theorem runStarts {s h u : Nat} (entry : s+1=2^(h+1)*u)
    (odd : u%2=1) :
    (s-1)/2=2^h*u-1 ∧ s=2^(h+1)*u-1 := by
  have up : 0<u := by omega
  have pow : 2^(h+1)*u=2*(2^h*u) := by rw [Nat.pow_succ]; ac_rfl
  have pos : 0<2^h*u := Nat.mul_pos (Nat.pow_pos (by decide)) up
  constructor <;> omega

theorem directSuffix {s h u m : Nat} (entry : s+1=2^(h+1)*u)
    (odd : u%2=1) (phase : 3^h*u=4*m+3) :
    Base0Direct27.Book ((s-1)/2) (h+2) (3*m+2) (h+1)
      (3*Base0Direct27.oddCost h+2^h*2) ∧
    Base0Direct27.Book s (h+3) (3*m+2) (h+1)
      (Base0Direct27.oddCost (h+1)) := by
  obtain ⟨lowStart,highStart⟩ := runStarts entry odd
  have lower := Base0Direct27.oddPrefix h u (by omega)
  have upper := Base0Direct27.oddPrefix (h+1) u (by omega)
  rw [←lowStart,phase,show 4*m+3-1=2+4*m by omega] at lower
  have scale : 3^(h+1)*u=3*(3^h*u) := by rw [Nat.pow_succ]; ac_rfl
  have upMid : 3^(h+1)*u-1=8+12*m := by
    rw [scale,phase]
    omega
  rw [←highStart,upMid] at upper
  have low := composeBook (fromPath lower) (fromPath (eoTail m))
  have high := composeBook (fromPath upper) (fromPath (eeTail m))
  rw [show 2+3*m=3*m+2 by omega] at low high
  constructor
  · simpa only [Nat.pow_one] using low
  · simpa only [show h+1+2=h+3 by omega, Nat.pow_zero,
      Nat.mul_zero, Nat.one_mul, Nat.zero_add, Nat.add_zero] using high

theorem auxSuffix {s h u i : Nat} (entry : s+1=2^(h+1)*u)
    (odd : u%2=1) (phase : 3^h*u=12*i+9) :
    Base0Direct27.Book ((s-1)/2) (h+2) (X i) h
      (Base0Direct27.oddCost h) ∧
    Base0Direct27.Book s (h+3) (Y i) (h+2)
      (3*Base0Direct27.oddCost (h+1)+2^(h+1)*2) := by
  obtain ⟨lowStart,highStart⟩ := runStarts entry odd
  have lower := Base0Direct27.oddPrefix h u (by omega)
  have upper := Base0Direct27.oddPrefix (h+1) u (by omega)
  rw [←lowStart,phase,show 12*i+9-1=8+12*i by omega] at lower
  have scale : 3^(h+1)*u=3*(3^h*u) := by rw [Nat.pow_succ]; ac_rfl
  have upMid : 3^(h+1)*u-1=26+36*i := by
    rw [scale,phase]
    omega
  rw [←highStart,upMid] at upper
  have low := composeBook (fromPath lower) (fromPath (eeAux i))
  have high := composeBook (fromPath upper) (fromPath (eoAux i))
  constructor
  · simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_zero,Nat.zero_add,
      Nat.add_zero] using low
  · simpa only [show h+1+2=h+3 by omega,
      show h+1+1=h+2 by omega] using high

theorem directBooks (j h u m : Nat) (entry : t j+1=2^(h+1)*u)
    (odd : u%2=1) (phase : 3^h*u=4*m+3) :
    Base0Direct27.Book (Y (g j)) (8+h) (3*m+2) (h+4)
      (3^(h+1)*23+2^6*(3*Base0Direct27.oddCost h+2^h*2)) ∧
    Base0Direct27.Book (Y (a j)) (65+h) (3*m+2) (h+39)
      (3^(h+1)*5927484912834604697+2^62*Base0Direct27.oddCost (h+1)) := by
  obtain ⟨low,high⟩ := directSuffix entry odd phase
  have lowAbs := composeBook (gPrefix j) low
  have highAbs := composeBook (aPrefix j) high
  constructor
  · simpa only [show 6+(h+2)=8+h by omega,
      show 3+(h+1)=h+4 by omega] using lowAbs
  · simpa only [show 62+(h+3)=65+h by omega,
      show 38+(h+1)=h+39 by omega] using highAbs

theorem auxBooks (j h u i : Nat) (entry : t j+1=2^(h+1)*u)
    (odd : u%2=1) (phase : 3^h*u=12*i+9) :
    Base0Direct27.Book (Y (g j)) (8+h) (X i) (h+3)
      (3^h*23+2^6*Base0Direct27.oddCost h) ∧
    Base0Direct27.Book (Y (a j)) (65+h) (Y i) (h+40)
      (3^(h+2)*5927484912834604697+
        2^62*(3*Base0Direct27.oddCost (h+1)+2^(h+1)*2)) := by
  obtain ⟨low,high⟩ := auxSuffix entry odd phase
  have lowAbs := composeBook (gPrefix j) low
  have highAbs := composeBook (aPrefix j) high
  constructor
  · simpa only [show 6+(h+2)=8+h by omega,
      show 3+h=h+3 by omega] using lowAbs
  · simpa only [show 62+(h+3)=65+h by omega,
      show 38+(h+2)=h+40 by omega] using highAbs

theorem directTransport (j h u m : Nat) (entry : t j+1=2^(h+1)*u)
    (odd : u%2=1) (phase : 3^h*u=4*m+3) :
    Converges (Y (g j)) → Converges (Y (a j)) := by
  obtain ⟨low,high⟩ := directBooks j h u m entry odd phase
  intro hg
  exact (bookConv high).mpr ((bookConv low).mp hg)

theorem auxTransport (j h u i : Nat) (entry : t j+1=2^(h+1)*u)
    (odd : u%2=1) (phase : 3^h*u=12*i+9)
    (payI : Transfer i) :
    Converges (Y (g j)) → Converges (Y (a j)) := by
  obtain ⟨low,high⟩ := auxBooks j h u i entry odd phase
  intro hg
  exact (bookConv high).mpr (payI ((bookConv low).mp hg))

private theorem powTwoModThree (n : Nat) :
    (2^n)%3=1 ∨ (2^n)%3=2 := by
  induction n with
  | zero => left; decide
  | succ n ih =>
    rcases ih with h|h
    · right
      rw [Nat.pow_succ,Nat.mul_mod,h]
    · left
      rw [Nat.pow_succ,Nat.mul_mod,h]

private theorem jEven (j u : Nat) (entry : t j+1=4*u) : j%2=0 := by
  have hm := congrArg (fun n : Nat => n%4) entry
  simp [t,Nat.add_mod,Nat.mul_mod] at hm
  omega

private theorem u81 (j u : Nat) (entry : t j+1=4*u) : u%81=3 := by
  have jeven : j%2=0 := jEven j u entry
  have jeq : j=2*(j/2) := by omega
  have hm := congrArg (fun n : Nat => n%324) entry
  rw [jeq] at hm
  simp [t,Nat.add_mod,Nat.mul_mod] at hm
  omega

theorem payAux (clean : CleanOdd) (j h u i : Nat)
    (entry : t j+1=2^(h+1)*u) (positive : 0<h)
    (phase : 3^h*u=12*i+9) : Transfer i := by
  have modClass : i%81=0 ∨ i%9=6 := by
    by_cases hOne : h=1
    · left
      have hu81 : u%81=3 := by
        rw [hOne] at entry
        change t j+1=4*u at entry
        exact u81 j u entry
      rw [hOne] at phase
      change 3*u=12*i+9 at phase
      omega
    · right
      have hTwo : 2≤h := by omega
      have productThree : 3 ∣ 2^(h+1)*u := by
        rw [←entry]
        apply Nat.dvd_of_mod_eq_zero
        simp [t,Nat.add_mod,Nat.mul_mod]
      have uThree : u%3=0 := by
        have prod0 : (2^(h+1)*u)%3=0 := Nat.dvd_iff_mod_eq_zero.mp productThree
        rw [Nat.mul_mod] at prod0
        rcases powTwoModThree (h+1) with hp|hp <;> rw [hp] at prod0 <;> omega
      obtain ⟨v,hv⟩ : ∃ v : Nat, u=3*v := ⟨u/3,by omega⟩
      obtain ⟨r,hr⟩ : ∃ r : Nat, h=2+r := ⟨h-2,by omega⟩
      have d27 : 27 ∣ 3^h*u := by
        refine ⟨3^r*v,?_⟩
        rw [hr,hv,Nat.pow_add]
        rw [show (3:Nat)^2=9 by decide]
        rw [show (27:Nat)=9*3 by decide]
        ac_rfl
      have hm : (3^h*u)%27=0 := Nat.dvd_iff_mod_eq_zero.mp d27
      omega
  have three : i%3=0 := by rcases modClass with h|h <;> omega
  have outQ : ∀ z, i≠Base0Corte58Q12.aQ z := by
    intro z eq
    rcases modClass with hi|hi
    · have a81 : Base0Corte58Q12.aQ z%81=9 := by
        unfold Base0Corte58Q12.aQ
        omega
      omega
    · have i9 : i%9=6 := hi
      have a9 : Base0Corte58Q12.aQ z%9=0 := by
        unfold Base0Corte58Q12.aQ
        omega
      omega
  by_cases even : i%2=0
  · exact Base0Q12H3EvenComplete.transferEvenDiv3 clean i even three
  have odd : i%2=1 := by omega
  by_cases fifteen : i%32=15
  · have inputs := Base0Q12H3Inputs.evenInputs clean
    exact Base0Q12H3Edges.pay15 inputs.2.1 inputs.2.2 three fifteen
  · exact Base0Q12H3Edges.payNon15 clean odd three outQ fifteen

private theorem powThreeOdd (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem factorTwo (n : Nat) (pos : 0<n) :
    ∃ k u : Nat, u%2=1 ∧ n=2^k*u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : n%2=1
    · exact ⟨0,n,hodd,by simp⟩
    · have heven : n%2=0 := by omega
      let m := n/2
      have mPos : 0<m := by dsimp [m]; omega
      have mLt : m<n := by dsimp [m]; omega
      obtain ⟨k,u,hu,heq⟩ := ih m mLt mPos
      refine ⟨k+1,u,hu,?_⟩
      have nEq : n=2*m := by dsimp [m]; omega
      rw [nEq,heq,Nat.pow_succ]
      ac_rfl

theorem transferJ (rem : Base0Q12H3Leaves.OutsideQ) (j : Nat)
    (guard : j%4≠1) : Transfer (a j) := by
  have clean : CleanOdd := Base0Q12H3Leaves.underOutside rem
  have positive : t j+1≠0 := by unfold t; omega
  obtain ⟨k,u,odd,representation⟩ :=
    factorTwo (t j+1) (by unfold t; omega)
  have kPos : 0<k := by
    by_cases kz : k=0
    · rw [kz] at representation
      simp only [Nat.pow_zero,Nat.one_mul] at representation
      have tEven : (t j+1)%2=0 := by unfold t; omega
      omega
    · omega
  let h := k-1
  have kEq : k=h+1 := by dsimp [h]; omega
  have entry : t j+1=2^(h+1)*u := by rw [←kEq]; exact representation
  let D := 3^h*u
  have dOdd : D%2=1 := by
    dsimp [D]
    rw [Nat.mul_mod,powThreeOdd,odd]
  have hg := carryG clean j
  by_cases direct : (3*D)%4=1
  · let m := D/4
    have phase : 3^h*u=4*m+3 := by
      dsimp [D,m] at *
      omega
    intro hx
    exact directTransport j h u m entry odd phase (hg hx)
  · have phaseMod : (3*D)%4=3 := by omega
    have hPos : 0<h := by
      by_cases hz : h=0
      · rw [hz] at entry
        dsimp [D] at phaseMod
        rw [hz] at phaseMod
        simp only [Nat.pow_zero,Nat.one_mul] at entry phaseMod
        have jBad : j%4=1 := by
          have hm := congrArg (fun n : Nat => n%8) entry
          simp [t,Nat.add_mod,Nat.mul_mod] at hm
          omega
        exact False.elim (guard jBad)
      · omega
    have dThree : 3 ∣ D := by
      obtain ⟨r,hr⟩ : ∃ r : Nat, h=r+1 := ⟨h-1,by omega⟩
      refine ⟨3^r*u,?_⟩
      dsimp [D]
      rw [hr,Nat.pow_succ]
      ac_rfl
    let i := (D-9)/12
    have phase : 3^h*u=12*i+9 := by
      dsimp [D,i] at *
      have dMod : (3^h*u)%3=0 := Nat.dvd_iff_mod_eq_zero.mp dThree
      omega
    have paid : Transfer i := payAux clean j h u i entry hPos phase
    intro hx
    exact auxTransport j h u i entry odd phase paid (hg hx)

theorem transferFamily (rem : Base0Q12H3Leaves.OutsideQ) (z : Nat)
    (guard : z%32=2 ∨ z%32=18 ∨ z%32=26) :
    Transfer (Base0Corte58Q12.aQ z) := by
  obtain ⟨j,hz⟩ : ∃ j : Nat, z=2+8*j := by
    rcases guard with h|h|h <;> refine ⟨z/8,?_⟩ <;> omega
  have jGuard : j%4≠1 := by
    rcases guard with h|h|h <;> omega
  rw [hz,←aEq]
  exact transferJ rem j jGuard

end Base0Q12H2Fusion
