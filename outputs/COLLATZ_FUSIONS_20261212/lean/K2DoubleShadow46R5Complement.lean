import D2Row379LowResidual

namespace K2DoubleShadow46R5Complement

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Variable620

def a (h : Nat) := 19 + 64*h
def q (h : Nat) := 6358958281 + 20920706406*h
def u (h : Nat) := 713769989240 + 2348273369088*h
def zEven (k : Nat) := 128768905190 + 847288609443*k
def zOdd (k : Nat) := 184137736637 + 282429536481*k

theorem entry (h : Nat) :
    K2DoubleShadow46.x (a h)+1=2^5*q h ∧ q h%2=1 := by
  unfold K2DoubleShadow46.x a q
  simp only [Nat.reducePow]
  omega

theorem exactR5 (j w : Nat) :
    K2DoubleShadow46.x j+1=2^5*w ∧ w%2=1 ↔ ∃ h, j=a h ∧ w=q h := by
  constructor
  · rintro ⟨eq, odd⟩
    have rem : (K2DoubleShadow46.x j+1)%64=32 := by rw [eq]; omega
    have reduced : (23+51*j)%64=32 := by
      unfold K2DoubleShadow46.x at rem
      omega
    have scaled : (59*(23+51*j))%64=32 := by rw [Nat.mul_mod, reduced]
    rw [show 59*(23+51*j)=64*(21+47*j)+(13+j) by omega, Nat.mul_add_mod] at scaled
    have hj : j=a (j/64) := by
      clear eq odd rem reduced
      unfold a
      omega
    refine ⟨j/64,hj,?_⟩
    rw [hj] at eq
    have check := (entry (j/64)).1
    clear odd rem reduced scaled hj
    omega
  · rintro ⟨h,rfl,rfl⟩
    exact entry h

theorem phaseOf (h : Nat) :
    K2DoubleShadow46.g 5 (q h)%256=(51+194*h)%256 := by
  unfold K2DoubleShadow46.g q
  simp only [Nat.reduceSub, Nat.reducePow]
  omega

theorem original (h : Nat) :
    K2DoubleShadow46.t (a h)=1245+4096*h ∧
    u h=Base65K2.originalIndex (K2DoubleShadow46.t (a h)) ∧
    Y (u h)=K2DoubleShadow46.y (a h) := by
  have ht : K2DoubleShadow46.t (a h)=1245+4096*h := by
    unfold K2DoubleShadow46.t a
    omega
  have hi := Base65K2.inputValue (K2DoubleShadow46.t (a h))
  rw [ht] at hi
  unfold Y at hi
  refine ⟨ht, ?_, ?_⟩
  · rw [ht]
    unfold u
    omega
  · unfold Y u K2DoubleShadow46.y a
    omega

theorem origin (h : Nat) : LowRank (u h) ∧ Eligible65 (u h) := by
  rw [show u h=308+324*(2202993793+7247757312*h) by unfold u; omega]
  exact rankOne65Eligible _

theorem evenExit (k : Nat) :
    Path (K2DoubleShadow46.m (a (2*k))) 15 (9*zEven k+2) 7 225088
      "EEEEEEOEOOOOOEO" ∧
    Path (Y (u (2*k))) 31 (zEven k) 15 1214816620
      "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEO" := by
  constructor
  · have base : Path 17364195412544 15 1158920146712 7 225088
        "EEEEEEOEOOOOOEO" := by unfold Path; decide +kernel
    rw [show K2DoubleShadow46.m (a (2*k))=17364195412544+2^15*(3486784401*k) by
          unfold K2DoubleShadow46.m a; omega,
        show 9*zEven k+2=1158920146712+3^7*(3486784401*k) by unfold zEven; omega]
    exact liftPath base _
  · have base : Path 19271789709500 31 128768905190 15 1214816620
        "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEO" := by unfold Path; decide +kernel
    rw [show Y (u (2*k))=19271789709500+2^31*(59049*k) by unfold Y u; omega,
        show zEven k=128768905190+3^15*(59049*k) by unfold zEven; omega]
    exact liftPath base _

theorem oddExit (k : Nat) :
    Path (K2DoubleShadow46.m (a (2*k+1))) 15 (9*zOdd k+2) 6 69568
      "EEEEEEOEOOOOOEE" ∧
    Path (Y (u (2*k+1))) 31 (zOdd k) 14 47024932
      "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEE" := by
  constructor
  · have base : Path 74491671038528 15 1657239629735 6 69568
        "EEEEEEOEOOOOOEE" := by unfold Path; decide +kernel
    rw [show K2DoubleShadow46.m (a (2*k+1))=74491671038528+2^15*(3486784401*k) by
          unfold K2DoubleShadow46.m a; omega,
        show 9*zOdd k+2=1657239629735+3^6*(3486784401*k) by unfold zOdd; omega]
    exact liftPath base _
  · have base : Path 82675170674876 31 184137736637 14 47024932
        "EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEE" := by unfold Path; decide +kernel
    rw [show Y (u (2*k+1))=82675170674876+2^31*(59049*k) by unfold Y u; omega,
        show zOdd k=184137736637+3^14*(59049*k) by unfold zOdd; omega]
    exact liftPath base _

def OutsideSix (i : Nat) : Prop :=
    (¬ ∃ j, i=K2Transfer16.u j) ∧
    (¬ ∃ j, i=K2D12LowResidual.u j) ∧
    (¬ ∃ t, t%4096=3293 ∧ i=Base65K2.originalIndex t) ∧
    (¬ ∃ j, i=K2DoubleShadow46R5.u j) ∧
    (¬ ∃ j, i=D2Row151LowResidual.index j) ∧
    (¬ ∃ j, i=D2Row379LowResidual.index j)

theorem outsideSix_iff (h : Nat) : OutsideSix (u h) ↔ h%8≠0 ∧ h%128≠35 := by
  have d12 : (∃ j, u h=K2D12LowResidual.u j) ↔ h%8=0 := by
    constructor
    · rintro ⟨j, eq⟩
      rw [K2D12LowResidual.u_value] at eq
      unfold u at eq
      omega
    · intro phase
      refine ⟨h/8, ?_⟩
      rw [K2D12LowResidual.u_value]
      unfold u
      omega
  have phase185 : (∃ j, u h=K2DoubleShadow46R5.u j) ↔ h%128=35 := by
    constructor
    · rintro ⟨j, eq⟩
      unfold u K2DoubleShadow46R5.u at eq
      omega
    · intro phase
      refine ⟨h/128, ?_⟩
      unfold u K2DoubleShadow46R5.u
      omega
  constructor
  · rintro ⟨_, noD12, _, no185, _, _⟩
    exact ⟨fun phase => noD12 (d12.mpr phase), fun phase => no185 (phase185.mpr phase)⟩
  · rintro ⟨noD12, no185⟩
    refine ⟨?_, fun hit => noD12 (d12.mp hit), ?_, fun hit => no185 (phase185.mp hit), ?_, ?_⟩
    · rintro ⟨j, eq⟩
      unfold u K2Transfer16.u at eq
      omega
    · intro hit
      obtain ⟨j, eq⟩ := (K2LongParameter.family_iff_parameter (u h)).mpr hit
      unfold u K2LongLowResidual.U at eq
      omega
    · rintro ⟨j, eq⟩
      unfold u D2Row151LowResidual.index at eq
      omega
    · rintro ⟨j, eq⟩
      unfold u D2Row379LowResidual.index at eq
      omega

def selected (s : Nat) := u (1+128*s)
def p (s : Nat) := 574133129686 + 56358560858112*s
def v (s : Nat) := 2906548969038 + 285315214344192*s
def meeting (s : Nat) := 3678601038941 + 361102068154368*s

theorem selectedPhase (s : Nat) :
    K2DoubleShadow46.g 5 (q (1+128*s))%256=245 ∧ OutsideSix (selected s) := by
  refine ⟨?_, (outsideSix_iff (1+128*s)).mpr ⟨by omega,by omega⟩⟩
  rw [phaseOf]
  omega

private theorem eligibleAtTwo {i : Nat} (parity : i%4=2) (ternary : (i+1)%3≠0) :
    Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, eq⟩
    omega
  · rintro ⟨k, eq⟩
    omega
  · rintro (⟨j,_,_,eq,_,_⟩ | ⟨j,_,_,eq,_,_⟩) <;> omega

theorem auxiliaries (s : Nat) :
    p s<selected s ∧ v s<selected s ∧
    LowRank (p s) ∧ Eligible0 (p s) ∧ LowRank (v s) ∧ Eligible0 (v s) := by
  refine ⟨by unfold selected u p; omega, by unfold selected u v; omega,
    ⟨3,71766641211+7044820107264*s,by decide,by omega,?_⟩,
    eligibleAtTwo (by unfold p; omega) (by unfold p; omega),
    ⟨4,181659310565+17832200896512*s,by decide,by omega,?_⟩,
    eligibleAtTwo (by unfold v; omega) (by unfold v; omega)⟩
  · unfold p
    simp only [Nat.reducePow]
    omega
  · unfold v
    simp only [Nat.reducePow]
    omega

theorem pathX (s : Nat) : Path (X (selected s)) 4 (X (p s)) 1 2 "EOEE" := by
  have base : Path 9186130074986 4 1722399389060 1 2 "EOEE" := by unfold Path; decide +kernel
  rw [show X (selected s)=9186130074986+2^4*(56358560858112*s) by
        unfold X selected u; omega,
      show X (p s)=1722399389060+3^1*(56358560858112*s) by unfold X p; omega]
  exact liftPath base _

theorem pathP (s : Nat) : Path (Y (p s)) 10 (meeting s) 5 878 "EOOEEOOOEE" := by
  have base : Path 15501594501542 10 3678601038941 5 878 "EOOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (p s)=15501594501542+2^10*(1486016741376*s) by unfold Y p; omega,
      show meeting s=3678601038941+3^5*(1486016741376*s) by unfold meeting; omega]
  exact liftPath base _

theorem pathV (s : Nat) : Path (X (v s)) 6 (meeting s) 3 92 "EEOOEO" := by
  have base : Path 8719646907116 6 3678601038941 3 92 "EEOOEO" := by unfold Path; decide +kernel
  rw [show X (v s)=8719646907116+2^6*(13374150672384*s) by unfold X v; omega,
      show meeting s=3678601038941+3^3*(13374150672384*s) by unfold meeting; omega]
  exact liftPath base _

theorem pathY (s : Nat) : Path (Y (selected s)) 8 (Y (v s)) 5 908 "EEOOOOEO" := by
  have base : Path 82675170674876 8 78476822164046 5 908 "EEOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (selected s)=82675170674876+2^8*(31701690482688*s) by
        unfold Y selected u; omega,
      show Y (v s)=78476822164046+3^5*(31701690482688*s) by unfold Y v; omega]
  exact liftPath base _

theorem transferOfSmaller (s : Nat)
    (smaller : ∀ i, i<selected s → LowRank i → Eligible0 i → Transfer i) :
    Transfer (selected s) := by
  intro hx
  obtain ⟨pLt,vLt,pRank,pEligible,vRank,vEligible⟩ := auxiliaries s
  have hp := (converges_shift _ 4).mpr hx
  rw [(pathX s).1] at hp
  have meet := (converges_shift _ 10).mpr (smaller _ pLt pRank pEligible hp)
  rw [(pathP s).1, ← (pathV s).1] at meet
  have hv := smaller _ vLt vRank vEligible ((converges_shift _ 6).mp meet)
  apply (converges_shift _ 8).mp
  rw [(pathY s).1]
  exact hv

theorem transferOfLow0 (base : LowResidual0) (s : Nat) : Transfer (selected s) :=
  transferOfSmaller s (fun i _ => base i)

theorem transferOfParameter (base : LowResidual0) (t : Nat)
    (phase : t%524288=5341) : Transfer (Base65K2.originalIndex t) := by
  have ht := (original (1+128*(t/524288))).1
  have eq : t=K2DoubleShadow46.t (a (1+128*(t/524288))) := by omega
  rw [eq, ← (original (1+128*(t/524288))).2.1]
  exact transferOfLow0 base (t/524288)

end K2DoubleShadow46R5Complement
