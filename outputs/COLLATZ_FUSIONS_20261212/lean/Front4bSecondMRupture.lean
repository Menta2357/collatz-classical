import Front4bNegativePeriod

namespace CollatzCharacterBridge.Front4bSecondMRupture

open StagedCylinder (Segment compose)
open Front4bNegativePeriod (RepeatM cost repeatBook shiftedHeight)
open Front4bAdaptiveRecharge (ChargedPrefix chargedBook chargedHeight firstChargedEvent)
open Front4bWideOverrun (Progress consumePhaseOne)

set_option maxHeartbeats 650000
set_option maxRecDepth 16000

abbrev p : Nat := 4194304
abbrev a0 : Nat := 4782969

private theorem atRupture {X R a : Nat} (physical : Segment X R 14 (20+a) cost)
    (strong : 3≤a) : (2*p)*(R+28)≤a0*(X+28)+28*p := by
  have exp : 23≤20+a := by omega
  have pow := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) exp
  have cut := Nat.mul_le_mul_right R pow
  rw [physical.book] at cut
  change 8388608*R≤4782969*X+16234477 at cut
  change 8388608*(R+28)≤4782969*(X+28)+28*4194304
  rw [Nat.mul_add,Nat.mul_add]
  clear physical strong exp pow
  omega

private theorem oneRuptureHeight {W X R q C a : Nat} (physical : RepeatM W q X C)
    (rupture : Segment X R 14 (20+a) cost) (strong : 3≤a) :
    (2*p^(q+1))*(R+28)≤a0^(q+1)*(W+28)+28*p^(q+1) := by
  have old := shiftedHeight physical
  calc
    _ = p^q*((2*p)*(R+28)) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ p^q*(a0*(X+28)+28*p) := Nat.mul_le_mul_left _ (atRupture rupture strong)
    _ = a0*(p^q*(X+28))+28*p^(q+1) := by simp only [Nat.mul_add,Nat.pow_succ]; ac_rfl
    _ ≤ a0*(a0^q*(W+28))+28*p^(q+1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ old) _
    _ = _ := by rw [Nat.pow_succ a0 q]; ac_rfl

/-- The two ruptures both contribute their factor of two. The initial
    height is still W, regardless of the size of the first new pivot. -/
theorem doubleHeight {W X R Y Q q r C D a b : Nat}
    (firstRun : RepeatM W q X C) (firstBreak : Segment X R 14 (20+a) cost) (firstStrong : 3≤a)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y Q 14 (20+b) cost) (secondStrong : 3≤b) :
    (4*p^(q+r+2))*(Q+7)≤a0^(q+r+2)*(W+112) := by
  have f := oneRuptureHeight firstRun firstBreak firstStrong
  have s := oneRuptureHeight secondRun secondBreak secondStrong
  have count : (q+1)+(r+1)=q+r+2 := by omega
  have pp : p^(q+1)*p^(r+1)=p^(q+r+2) := by rw [←Nat.pow_add,count]
  have aa : a0^(q+1)*a0^(r+1)=a0^(q+r+2) := by rw [←Nat.pow_add,count]
  have pq : p^(q+1)≤a0^(q+1) := Nat.pow_le_pow_left (by decide) _
  have pt : p^(q+r+2)≤a0^(q+r+2) := Nat.pow_le_pow_left (by decide) _
  have err1 : 28*(a0^(r+1)*p^(q+1))≤28*a0^(q+r+2) := by
    rw [←aa,Nat.mul_comm (a0^(q+1)) (a0^(r+1))]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pq)
  have err2 := Nat.mul_le_mul_left 56 pt
  calc
    (4*p^(q+r+2))*(Q+7) ≤ (4*p^(q+r+2))*(Q+28) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*p^(q+1))*((2*p^(r+1))*(Q+28)) := by rw [←pp,show (4:Nat)=2*2 by decide]; ac_rfl
    _ ≤ (2*p^(q+1))*(a0^(r+1)*(R+28)+28*p^(r+1)) := Nat.mul_le_mul_left _ s
    _ = a0^(r+1)*((2*p^(q+1))*(R+28))+56*p^(q+r+2) := by
      rw [Nat.mul_add,←pp]
      change _ = _+(2*28)*(p^(q+1)*p^(r+1))
      ac_rfl
    _ ≤ a0^(r+1)*(a0^(q+1)*(W+28)+28*p^(q+1))+56*p^(q+r+2) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ f) _
    _ = a0^(q+r+2)*(W+28)+28*(a0^(r+1)*p^(q+1))+56*p^(q+r+2) := by
      rw [Nat.mul_add,←aa]
      ac_rfl
    _ ≤ a0^(q+r+2)*(W+28)+28*a0^(q+r+2)+56*a0^(q+r+2) :=
      Nat.add_le_add (Nat.add_le_add_left err1 _) err2
    _ = _ := by
      rw [show W+112=(W+28)+28+56 by omega]
      simp only [Nat.mul_add]
      ac_rfl

private theorem multiplyBounds {F G U V Q X W : Nat} (first : F*Q≤G*W) (second : U*X≤V*Q) :
    (F*U)*X≤(G*V)*W := by
  calc
    _ = F*(U*X) := by ac_rfl
    _ ≤ F*(V*Q) := Nat.mul_le_mul_left _ second
    _ = V*(F*Q) := by ac_rfl
    _ ≤ V*(G*W) := Nat.mul_le_mul_left _ first
    _ = _ := by ac_rfl

/-- Count the full M clock and the mixed pairs together. The latter have
    a slightly lower multiplicative price. -/
private theorem aggregate {W Q X t m n d : Nat}
    (broken : (4*p^t)*(Q+7)≤a0^t*(W+112))
    (afterwards : (4^m*8^n*256^d)*(X+7)≤(9^m*9^n*193^d)*(Q+7)) :
    (4*4^m*p^(t+n)*256^d)*(X+7)≤(9^m*a0^(t+n)*193^d)*(W+112) := by
  have all := multiplyBounds broken afterwards
  have cheaper : 9^n*p^n≤8^n*a0^n := by
    rw [←Nat.mul_pow,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide : 9*p≤8*a0) _
  refine Nat.le_of_mul_le_mul_left ?_ (show 0<(8:Nat)^n from Nat.pow_pos (by decide))
  calc
    8^n*((4*4^m*p^(t+n)*256^d)*(X+7))=
        p^n*((4*p^t*(4^m*8^n*256^d))*(X+7)) := by rw [Nat.pow_add p t n]; ac_rfl
    _ ≤ p^n*((a0^t*(9^m*9^n*193^d))*(W+112)) := Nat.mul_le_mul_left _ all
    _ = (9^n*p^n)*(9^m*a0^t*193^d*(W+112)) := by ac_rfl
    _ ≤ (8^n*a0^n)*(9^m*a0^t*193^d*(W+112)) := Nat.mul_le_mul_right _ cheaper
    _ = 8^n*((9^m*a0^(t+n)*193^d)*(W+112)) := by rw [Nat.pow_add a0 t n]; ac_rfl

private theorem blockPowers (m l : Nat) :
    (193^(3*m+l)*9^m)*a0^(2*l) ≤ (256^(3*m+l)*4^m)*p^(2*l) := by
  have lo : (193^(3*m+l)*9^m)*a0^(2*l)=(193^3*9)^m*(193*a0^2)^l := by
    rw [Nat.pow_add 193 (3*m) l,Nat.pow_mul 193 3 m,Nat.pow_mul a0 2 l]
    simp only [Nat.mul_pow]; ac_rfl
  have hi : (256^(3*m+l)*4^m)*p^(2*l)=(256^3*4)^m*(256*p^2)^l := by
    rw [Nat.pow_add 256 (3*m) l,Nat.pow_mul 256 3 m,Nat.pow_mul p 2 l]
    simp only [Nat.mul_pow]; ac_rfl
  rw [lo,hi]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) m) (Nat.pow_le_pow_left (by decide) l)

private theorem spent {W X m n l e : Nat} (quota : n≤2*l)
    (accum : (4*4^m*p^n*256^(3*m+l+e))*(X+7)≤(9^m*a0^n*193^(3*m+l+e))*(W+112)) :
    (4*256^e)*(X+7)≤193^e*(W+112) := by
  let k := 2*l-n
  have nk : n+k=2*l := by dsimp only [k]; omega
  have pp : p^n*p^k=p^(2*l) := by rw [←Nat.pow_add,nk]
  have aa : a0^n*a0^k=a0^(2*l) := by rw [←Nat.pow_add,nk]
  have pad : (4*4^m*p^(2*l)*256^(3*m+l+e))*(X+7)≤(9^m*a0^(2*l)*193^(3*m+l+e))*(W+112) := by
    calc
      _ = p^k*((4*4^m*p^n*256^(3*m+l+e))*(X+7)) := by rw [←pp]; ac_rfl
      _ ≤ p^k*((9^m*a0^n*193^(3*m+l+e))*(W+112)) := Nat.mul_le_mul_left _ accum
      _ ≤ a0^k*((9^m*a0^n*193^(3*m+l+e))*(W+112)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : p≤a0) _)
      _ = _ := by rw [←aa]; ac_rfl
  let f := (256:Nat)^(3*m+l)*4^m*p^(2*l)
  have fp : 0<f := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))
  refine Nat.le_of_mul_le_mul_left ?_ fp
  calc
    f*((4*256^e)*(X+7)) = (4*4^m*p^(2*l)*256^(3*m+l+e))*(X+7) := by
      rw [Nat.pow_add]; dsimp only [f]; ac_rfl
    _ ≤ (9^m*a0^(2*l)*193^(3*m+l+e))*(W+112) := pad
    _ = ((193^(3*m+l)*9^m)*a0^(2*l))*(193^e*(W+112)) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (blockPowers m l)

/-- Doses after the second rupture can be interleaved with both kinds
    of weak pairs. No restart from the larger pivot is introduced. -/
theorem secondMargin {N W X R Y Q Z q r C D a b m n l e F : Nat} (large : 505≤N)
    (firstRun : RepeatM W q X C) (firstBreak : Segment X R 14 (20+a) cost) (firstStrong : 3≤a)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y Q 14 (20+b) cost) (secondStrong : 3≤b)
    (quota : q+r+2+n≤2*l) (path : ChargedPrefix N Q Z m n (3*m+l+e) F) :
    (4*256^e)*(Z+7)≤193^e*(W+112) :=
  spent quota (aggregate (doubleHeight firstRun firstBreak firstStrong secondRun secondBreak secondStrong)
    (chargedHeight large path))

private theorem widthPrice {W Z N : Nat} (large : 505≤N) (high : W<15*N)
    (bill : 4*(Z+7)≤W+112) : Z<5*N := by omega

private theorem downPrice {W Z N : Nat} (large : 505≤N) (high : W<15*N)
    (bill : (4*256^5)*(Z+7)≤193^5*(W+112)) : Z<N := by
  simp only [Nat.reducePow,Nat.reduceMul] at bill
  omega

private theorem firstCombinedEvent {N W X t m n d B e : Nat} (margin : 1≤t+e)
    (physical : ChargedPrefix N W X m n d B) (enough : 3*m+(t+n+1)/2+e≤d) :
    ∃ U a b C, U%3=1 ∧ ChargedPrefix N W U a b (3*a+(t+b+1)/2+e) C := by
  induction physical with
  | nil => omega
  | @weak x y m n d B a b C _ _ ih =>
    have fewer : (t+n+1)/2≤(t+n+b+1)/2 := by omega
    exact ih (by omega)
  | @two x y m n d B run above dose ih =>
    by_cases earlier : 3*m+(t+n+1)/2+e≤d
    · exact ih earlier
    have count : d+1=3*m+(t+n+1)/2+e := by omega
    have book : 4*y=3*x+1 := dose.book
    have phase : y%3=1 := by omega
    exact ⟨y,m,n,_,phase,count ▸ (ChargedPrefix.two run above dose)⟩

/-- First crossing of the second-rupture budget. The crossing is a real
    dose and gives the phase needed by the existing consumer. -/
theorem secondReenter {N W Y₀ X R Y Q Z q r C D a b m n d F j S B : Nat}
    (large : 505≤N) (yLow : 15*N<2*Y₀) (yHigh : Y₀<8*N) (high : W<15*N)
    (origin : Segment N W j S B)
    (firstRun : RepeatM W q X C) (firstBreak : Segment X R 14 (20+a) cost) (firstStrong : 3≤a)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y Q 14 (20+b) cost) (secondStrong : 3≤b)
    (path : ChargedPrefix N Q Z m n d F) (enough : 3*m+(q+r+2+n+1)/2≤d) : Progress N Y₀ := by
  have pos : 1≤q+r+2+0 := by omega
  obtain ⟨U,u,v,G,phase,first⟩ := firstCombinedEvent pos path (by simpa using enough)
  have quota : q+r+2+v≤2*((q+r+2+v+1)/2) := by omega
  have bill := secondMargin large firstRun firstBreak firstStrong secondRun secondBreak secondStrong
    quota first
  have width := widthPrice large high (by simpa using bill)
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint secondBreak.physical]
    exact ⟨step_pos _,step_odd _⟩
  have endBits : 0<U ∧ U%2=1 := by
    rw [←A2Header.physical_endpoint (chargedBook first).physical]
    exact ⟨orbit_pos Q bits.1 _,orbit_odd Q bits.2 _⟩
  have firstHistory := compose (compose origin (repeatBook firstRun)) firstBreak
  have secondHistory := compose (compose firstHistory (repeatBook secondRun)) secondBreak
  exact consumePhaseOne (by omega) yLow yHigh width endBits.1 endBits.2 phase
    (compose secondHistory (chargedBook first))

/-- Five more real doses of excess settle the original debt by descent. -/
theorem secondDescend {N W X R Y Q Z q r C D a b m n d F j S B : Nat}
    (large : 505≤N) (high : W<15*N) (origin : Segment N W j S B)
    (firstRun : RepeatM W q X C) (firstBreak : Segment X R 14 (20+a) cost) (firstStrong : 3≤a)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y Q 14 (20+b) cost) (secondStrong : 3≤b)
    (path : ChargedPrefix N Q Z m n d F) (enough : 3*m+(q+r+2+n+1)/2+5≤d) :
    A2CertifiedLanding.Descended N := by
  have pos : 1≤q+r+2+5 := by omega
  obtain ⟨U,u,v,G,_,first⟩ := firstCombinedEvent pos path enough
  have quota : q+r+2+v≤2*((q+r+2+v+1)/2) := by omega
  have bill := secondMargin large firstRun firstBreak firstStrong secondRun secondBreak secondStrong
    quota first
  have below := downPrice large high bill
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint secondBreak.physical]
    exact ⟨step_pos _,step_odd _⟩
  have endBits : 0<U ∧ U%2=1 := by
    rw [←A2Header.physical_endpoint (chargedBook first).physical]
    exact ⟨orbit_pos Q bits.1 _,orbit_odd Q bits.2 _⟩
  have firstHistory := compose (compose origin (repeatBook firstRun)) firstBreak
  have secondHistory := compose (compose firstHistory (repeatBook secondRun)) secondBreak
  exact ⟨U,_,_,_,endBits.1,endBits.2,below,compose secondHistory (chargedBook first)⟩

end CollatzCharacterBridge.Front4bSecondMRupture
