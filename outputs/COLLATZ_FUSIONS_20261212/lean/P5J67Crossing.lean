import TerrasClock

namespace P5J67Crossing

open TerrasClock

set_option exponentiation.threshold 1024

private theorem shortcut_add_even (x d : Nat) :
    shortcut (x+2*d)=shortcut x+(if x%2=1 then 3*d else d) := by
  have parity : (x+2*d)%2=x%2 := by omega
  by_cases odd : x%2=1
  · have fromX := shortcut_odd odd
    have shifted := shortcut_odd (show (x+2*d)%2=1 by rwa [parity])
    rw [if_pos odd]
    omega
  · have fromX := shortcut_even (show x%2=0 by omega)
    have shifted := shortcut_even (show (x+2*d)%2=0 by omega)
    rw [if_neg odd]
    omega

private theorem liftOrbit (N L h : Nat) {i : Nat} (bound : i≤L) :
    orbit (N+2^L*h) i=orbit N i+2^(L-i)*3^(oddCount N i)*h := by
  induction i with
  | zero => simp [orbit,oddCount]
  | succ i ih =>
    have exp : L-i=(L-(i+1))+1 := by omega
    have scale : 2^(L-i)*3^(oddCount N i)*h =
        2*(2^(L-(i+1))*3^(oddCount N i)*h) := by
      rw [exp,Nat.pow_succ]
      ac_rfl
    simp only [orbit_succ]
    rw [ih (by omega),scale,shortcut_add_even]
    by_cases odd : orbit N i%2=1
    · simp only [odd,if_pos,oddCount,Nat.pow_succ]
      ac_rfl
    · simp only [odd,if_false,oddCount,Nat.add_zero]

private theorem liftParity (N L h : Nat) {i : Nat} (bound : i<L) :
    orbit (N+2^L*h) i%2=orbit N i%2 := by
  rw [liftOrbit N L h (Nat.le_of_lt bound)]
  have exp : L-i=(L-i-1)+1 := by omega
  have scale : 2^(L-i)*3^(oddCount N i)*h =
      2*(2^(L-i-1)*3^(oddCount N i)*h) := by
    have power : 2^(L-i)=2^(L-i-1)*2 := (congrArg (fun e => 2^e) exp).trans (Nat.pow_succ ..)
    rw [power]
    ac_rfl
  rw [scale]
  omega

private theorem liftBooks (N L h : Nat) {s : Nat} (bound : s≤L) :
    oddCount (N+2^L*h) s=oddCount N s ∧
      oddRuns (N+2^L*h) s=oddRuns N s ∧
      additive (N+2^L*h) s=additive N s := by
  induction s with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ s ih =>
    obtain ⟨count,runs,book⟩ := ih (by omega)
    have parity := liftParity N L h (show s<L by omega)
    have prior := liftParity N L h (show s-1<L by omega)
    refine ⟨?_,?_,?_⟩
    · simp only [oddCount,parity,count]
    · simp only [oddRuns_succ,parity,prior,runs]
    · simp only [additive,parity,book]

/-- Check confinement by following the shortcut orbit once. -/
private def safePrefix (x s d : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (2^s≤3^d) &&
      safePrefix (shortcut x) (s+1) (d+if x%2=1 then 1 else 0) n

private theorem safePrefix_sound (N : Nat) {n : Nat} :
    ∀ s, safePrefix (orbit N s) s (oddCount N s) n=true →
      ∀ i<n, 2^(s+i)≤3^(oddCount N (s+i)) := by
  induction n with
  | zero => intro s _ i bound; omega
  | succ n ih =>
    intro s h i bound
    change (decide (2^s≤3^(oddCount N s)) &&
      safePrefix (orbit N (s+1)) (s+1) (oddCount N (s+1)) n)=true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨head,tail⟩ := h
    cases i with
    | zero => simpa only [Nat.add_zero] using of_decide_eq_true head
    | succ i =>
      have h := ih (s+1) tail i (by omega)
      rwa [show s+1+i=s+(i+1) by omega] at h

private theorem baseCrossing {N S : Nat}
    (before : safePrefix N 0 0 S=true)
    (crossing : 3^(oddCount N S)<2^S) : FirstContraction N S := by
  refine ⟨crossing,fun i hi => ?_⟩
  simpa only [Nat.zero_add] using safePrefix_sound N 0 before i hi

private theorem liftCrossing {N S D R B : Nat} (h : Nat)
    (crossing : FirstContraction N S)
    (count : oddCount N S=D) (runs : oddRuns N S=R)
    (book : additive N S=B) :
    let M := N+2^(S+1)*h
    FirstContraction M S ∧ oddCount M S=D ∧ oddRuns M S=R ∧
      additive M S=B ∧ orbit M S=orbit N S+2*3^D*h := by
  obtain ⟨countLift,runsLift,bookLift⟩ := liftBooks N (S+1) h (show S≤S+1 by omega)
  have endpoint := liftOrbit N (S+1) h (show S≤S+1 by omega)
  rw [show S+1-S=1 by omega,count] at endpoint
  refine ⟨⟨by rw [countLift]; exact crossing.1,fun i hi => ?_⟩,countLift.trans count,
    runsLift.trans runs,bookLift.trans book,by simpa only [Nat.pow_one] using endpoint⟩
  rw [(liftBooks N (S+1) h (show i≤S+1 by omega)).1]
  exact crossing.2 i hi

def seed89 (h : Nat) : Nat :=
  67443434068816860188844604758595013470721775945965190933911943837783846863343311113343+2^288*h

def seed90 (h : Nat) : Nat :=
  3423185774565906448519445773289109955287018773234228600571277297260256649952998609898623+2^292*h

def seed91 (h : Nat) : Nat :=
  46855024416337077422339958550146551565071938591230299316517783287612760454163184529951871+2^295*h

set_option maxRecDepth 8192 in
theorem crossing89 (h : Nat) :
    FirstContraction (seed89 h) 287 ∧ oddCount (seed89 h) 287=181 ∧
      oddRuns (seed89 h) 287=89 ∧
      additive (seed89 h) 287=
        1521000725663032325541066887695858809196510297284462709827720706570042805077952857216691 ∧
      orbit (seed89 h) 287=
        61983775231069449502737703829022054972560694766807553018845361617998336639911152759915+2*3^181*h := by
  have lifted := liftCrossing (N := seed89 0) h
    (baseCrossing (S := 287) (by decide) (by decide))
    (D := 181) (R := 89)
    (B := 1521000725663032325541066887695858809196510297284462709827720706570042805077952857216691)
    (by decide) (by decide) (by decide)
  simpa only [seed89,Nat.mul_zero,Nat.add_zero] using lifted

set_option maxRecDepth 8192 in
theorem crossing90 (h : Nat) :
    FirstContraction (seed90 h) 291 ∧ oddCount (seed90 h) 291=183 ∧
      oddRuns (seed90 h) 291=90 ∧
      additive (seed90 h) 291=
        13689099490709204075108347158826630017560023806356173719344546260310148142488660729809995 ∧
      orbit (seed90 h) 291=
        1769666151522123890121727401950716261321966905617240788237462869294020465429355770681867+2*3^183*h := by
  have lifted := liftCrossing (N := seed90 0) h
    (baseCrossing (S := 291) (by decide) (by decide))
    (D := 183) (R := 90)
    (B := 13689099490709204075108347158826630017560023806356173719344546260310148142488660729809995)
    (by decide) (by decide) (by decide)
  simpa only [seed90,Nat.mul_zero,Nat.add_zero] using lifted

set_option maxRecDepth 8192 in
theorem crossing91 (h : Nat) :
    FirstContraction (seed91 h) 294 ∧ oddCount (seed91 h) 294=185 ∧
      oddRuns (seed91 h) 294=91 ∧
      additive (seed91 h) 294=
        123202639094318141837885085785950876036371663303573638121261395552229436456694626687168163 ∧
      orbit (seed91 h) 294=
        27250191991831151985440289812464040312440173266707474114762241602954245400422821042699549+2*3^185*h := by
  have lifted := liftCrossing (N := seed91 0) h
    (baseCrossing (S := 294) (by decide) (by decide))
    (D := 185) (R := 91)
    (B := 123202639094318141837885085785950876036371663303573638121261395552229436456694626687168163)
    (by decide) (by decide) (by decide)
  simpa only [seed91,Nat.mul_zero,Nat.add_zero] using lifted

/-- Shortcut source parities, in chronological order. -/
def shortcutBits (x : Nat) : Nat → List Bool
  | 0 => []
  | t+1 => (x%2==1)::shortcutBits (shortcut x) t

private theorem bitsOfParity {x y t : Nat}
    (same : ∀ i<t, orbit x i%2=orbit y i%2) : shortcutBits x t=shortcutBits y t := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    have head := same 0 (by omega)
    change x%2=y%2 at head
    have tail := ih (x := shortcut x) (y := shortcut y) (by
      intro i bound
      have h := same (1+i) (by omega)
      rw [orbit_add x 1 i,orbit_add y 1 i] at h
      exact h)
    simp only [shortcutBits,head,tail]

def prefix28 : List Nat :=
  [1,1,1,1,1,1,2,2,1,1,2,3,3,1,2,1,1,1,1,2,1,2,1,1,5,1,2,2]

def valuationWord (m r a : Nat) : List Nat :=
  prefix28 ++ (List.replicate m [1,2]).flatten ++ [2] ++ List.replicate r 1 ++ [2,a]

def wordBits (w : List Nat) : List Bool :=
  w.flatMap (fun a => true::List.replicate (a-1) false)

set_option maxRecDepth 8192 in
theorem word89 (h : Nat) : shortcutBits (seed89 h) 287=wordBits (valuationWord 75 0 14) := by
  have same := bitsOfParity (t := 287) (x := seed89 h) (y := seed89 0) (by
    intro i hi
    simpa only [seed89,Nat.mul_zero,Nat.add_zero] using
      liftParity (seed89 0) 288 h (show i<288 by omega))
  exact same.trans (by decide)

set_option maxRecDepth 8192 in
theorem word90 (h : Nat) : shortcutBits (seed90 h) 291=wordBits (valuationWord 76 0 15) := by
  have same := bitsOfParity (t := 291) (x := seed90 h) (y := seed90 0) (by
    intro i hi
    simpa only [seed90,Nat.mul_zero,Nat.add_zero] using
      liftParity (seed90 0) 292 h (show i<292 by omega))
  exact same.trans (by decide)

set_option maxRecDepth 8192 in
theorem word91 (h : Nat) : shortcutBits (seed91 h) 294=wordBits (valuationWord 77 0 15) := by
  have same := bitsOfParity (t := 294) (x := seed91 h) (y := seed91 0) (by
    intro i hi
    simpa only [seed91,Nat.mul_zero,Nat.add_zero] using
      liftParity (seed91 0) 295 h (show i<295 by omega))
  exact same.trans (by decide)

private theorem liftResidue (N L h d : Nat) (bound : d≤L) :
    (N+2^L*h)%2^d=N%2^d := by
  have factor : 2^L=2^d*2^(L-d) := by
    rw [←Nat.pow_add,Nat.add_sub_of_le bound]
  rw [factor,Nat.mul_assoc,Nat.add_mod]
  simp

def DisjointHistoricalJ67 (N : Nat) : Prop :=
  N%2^48=73873745235071 ∧
  N%2^77≠113175603106357362281599 ∧
  N%2^153≠7491639191422672305370100124661482726287199359 ∧
  N%2^161≠2496185461967838533744425546728214610794643967103 ∧
  N%2^264≠8443079851719293608974177077802627407724359774686314807070094522001868983880831

private theorem liftDisjoint {N L : Nat} (h : Nat) (bound : 264≤L)
    (base : DisjointHistoricalJ67 N) : DisjointHistoricalJ67 (N+2^L*h) := by
  unfold DisjointHistoricalJ67 at base ⊢
  rw [liftResidue N L h 48 (by omega),liftResidue N L h 77 (by omega),
    liftResidue N L h 153 (by omega),liftResidue N L h 161 (by omega),
    liftResidue N L h 264 bound]
  exact base

theorem disjoint89 (h : Nat) : DisjointHistoricalJ67 (seed89 h) := by
  simpa only [seed89,Nat.mul_zero,Nat.add_zero] using
    liftDisjoint (N := seed89 0) (L := 288) h (by decide) (by unfold DisjointHistoricalJ67; decide)

theorem disjoint90 (h : Nat) : DisjointHistoricalJ67 (seed90 h) := by
  simpa only [seed90,Nat.mul_zero,Nat.add_zero] using
    liftDisjoint (N := seed90 0) (L := 292) h (by decide) (by unfold DisjointHistoricalJ67; decide)

theorem disjoint91 (h : Nat) : DisjointHistoricalJ67 (seed91 h) := by
  simpa only [seed91,Nat.mul_zero,Nat.add_zero] using
    liftDisjoint (N := seed91 0) (L := 295) h (by decide) (by unfold DisjointHistoricalJ67; decide)

theorem descent89 (h : Nat) : orbit (seed89 h) 287<seed89 h ∧
    ∀ t<287, seed89 h≤orbit (seed89 h) t := by
  obtain ⟨first,_,_,_,endpoint⟩ := crossing89 h
  refine ⟨?_,fun _ ht => prior_no_descent first ht⟩
  rw [endpoint,seed89]
  exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right h (by decide))

theorem descent90 (h : Nat) : orbit (seed90 h) 291<seed90 h ∧
    ∀ t<291, seed90 h≤orbit (seed90 h) t := by
  obtain ⟨first,_,_,_,endpoint⟩ := crossing90 h
  refine ⟨?_,fun _ ht => prior_no_descent first ht⟩
  rw [endpoint,seed90]
  exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right h (by decide))

theorem descent91 (h : Nat) : orbit (seed91 h) 294<seed91 h ∧
    ∀ t<294, seed91 h≤orbit (seed91 h) t := by
  obtain ⟨first,_,_,_,endpoint⟩ := crossing91 h
  refine ⟨?_,fun _ ht => prior_no_descent first ht⟩
  rw [endpoint,seed91]
  exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right h (by decide))

end P5J67Crossing
