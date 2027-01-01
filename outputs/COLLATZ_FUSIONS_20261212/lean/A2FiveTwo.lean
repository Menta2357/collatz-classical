import A2HalfAdaptive

namespace CollatzCharacterBridge.A2FiveTwo

open A2Header (Physical)
open FixedSourceRun (Ones)
open StagedCylinder (Segment compose)
open P5R3S5 (transport)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def originalCost (h : Nat) : Nat := 33*3^(h+2)-2^(h+6)
def sourceCost (h : Nat) : Nat := 45*3^(h+2)-2^(h+6)

private theorem edge {x y a : Nat} (hx : 0<x) (hxo : x%2=1)
    (hy : 0<y) (hyo : y%2=1) (ha : 0<a) (hf : 3*x+1=2^a*y) :
    Segment x y 1 a 1 :=
  ⟨Physical.edge hx hxo hy hyo ha hf, hf.symm⟩

theorem fixed_heads {Y S : Nat} (pair : Y=9*S+4) (five : 3*Y+1=32*step Y) :
    Segment Y (step Y) 1 5 1 ∧ Segment S (2*step Y+1) 3 4 29 := by
  have yo : Y%2=1 := by omega
  have hy : 0<Y := by omega
  let u := S/32
  let A := 7+24*u
  let D := 11+36*u
  have hs : S=9+32*u := by dsimp only [u]; omega
  have hz : step Y=8+27*u := by omega
  have sa : Segment S A 1 2 1 :=
    edge (by omega) (by omega) (by dsimp [A]; omega) (by dsimp [A]; omega)
      (by decide) (by dsimp [A]; omega)
  have ad : Segment A D 1 1 1 :=
    edge (by dsimp [A]; omega) (by dsimp [A]; omega)
      (by dsimp [D]; omega) (by dsimp [D]; omega)
      (by decide) (by dsimp [A,D]; omega)
  have df : Segment D (2*step Y+1) 1 1 1 :=
    edge (by dsimp [D]; omega) (by dsimp [D]; omega) (by omega) (by omega)
      (by decide) (by dsimp [D]; omega)
  exact ⟨P5R3S5.step_segment Y 5 hy yo (by decide) five, compose (compose sa ad) df⟩

theorem lifted_ones {Z h : Nat} (zo : Z%2=1) (run : Ones Z h) :
    Ones (2*Z+1) (h+1) ∧ orbit (2*Z+1) (h+1)=3*orbit Z h+2 := by
  let F := 2*Z+1
  have first := step_mul_two (x:=F) (by dsimp [F]; omega)
  have shift : ∀ i, i≤h → orbit F (i+1)=3*orbit Z i+2 := by
    intro i
    induction i with
    | zero =>
      intro _
      change step F=3*Z+2
      change step F*2=3*(2*Z+1)+1 at first
      omega
    | succ i ih =>
      intro hi
      have related := ih (by omega)
      have hz := run i (by omega)
      have oddNext := orbit_odd Z zo (i+1)
      have phase : orbit F (i+1)%4=3 := by omega
      have next := step_mul_two phase
      change orbit F (i+2)*2=3*orbit F (i+1)+1 at next
      change orbit F (i+2)=3*orbit Z (i+1)+2
      omega
  refine ⟨?_,shift h (by omega)⟩
  intro i hi
  change 3*orbit F i+1=2*orbit F (i+1)
  cases i with
  | zero =>
    change 3*F+1=2*step F
    simpa only [Nat.mul_comm (step F) 2] using first.symm
  | succ i =>
    rw [shift i (by omega),shift (i+1) (by omega)]
    have hz := run i (by omega)
    omega

theorem local_tails {Y S h : Nat} (pair : Y=9*S+4) (five : 3*Y+1=32*step Y)
    (run : Ones (step Y) h)
    (two : 3*orbit (step Y) h+1=4*orbit (step Y) (h+1)) :
    ∃ β, 0<β ∧ Segment Y (orbit (step Y) (h+2)) (h+3) (h+7+β) (originalCost h) ∧
      Segment S (orbit (step Y) (h+2)) (h+5) (h+7+β) (sourceCost h) := by
  let Z := step Y
  let F := 2*Z+1
  let W := orbit Z (h+1)
  let P := orbit Z (h+2)
  have ⟨runF,paired⟩ := lifted_ones (step_odd Y) run
  change Ones F (h+1) at runF
  change orbit F (h+1)=3*orbit Z h+2 at paired
  change 3*orbit Z h+1=4*W at two
  obtain ⟨β,hβ,factor⟩ := P5R3S5.actual_step_factor W (orbit_odd Z (step_odd Y) (h+1))
  change 3*W+1=2^β*P at factor
  have scaled : 2^(β+2)*P=4*(2^β*P) := by
    rw [Nat.pow_add, show (2:Nat)^2=4 by decide]
    ac_rfl
  have last : 3*orbit F (h+1)+1=2^(β+2)*P := by rw [scaled,←factor]; omega
  have endF : orbit F (h+2)=P := by
    have phys := Physical.edge (orbit_pos F (by dsimp [F]; omega) (h+1))
      (orbit_odd F (by dsimp [F]; omega) (h+1))
      (orbit_pos Z (step_pos Y) (h+2)) (orbit_odd Z (step_odd Y) (h+2))
      (by omega : 0<β+2) last
    have ep := A2Header.physical_endpoint phys
    simpa only [←orbit_add] using ep
  obtain ⟨_,_,_,sf,sz⟩ := A2HalfAdaptive.local_capture F F h (β+2)
    (by dsimp [F]; omega) (by dsimp [F]; omega) (by omega) runF (by omega)
    (by rw [endF]; exact last)
  have hhalf : A2HalfAdaptive.half F=Z := by dsimp [A2HalfAdaptive.half,F]; omega
  rw [endF] at sf sz
  rw [hhalf] at sz
  obtain ⟨frontY,frontS⟩ := fixed_heads pair five
  change Segment Y Z 1 5 1 at frontY
  change Segment S F 3 4 29 at frontS
  have oy := compose frontY sz
  have ss := compose frontS sf
  have c := A2HalfAdaptive.cost_formulas h
  rw [c.2] at oy
  rw [c.1] at ss
  have eY : 3^(h+2)*1+2^5*(3^(h+2)-2^(h+1))=originalCost h := by
    unfold originalCost
    have p : (2:Nat)^(h+6)=32*2^(h+1) := by
      rw [show h+6=(h+1)+5 by omega,Nat.pow_add]
      ac_rfl
    have q : (2:Nat)^(h+1)≤3^(h+2) := Nat.le_trans
      (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [p]
    omega
  have eS : 3^(h+2)*29+2^4*(3^(h+2)-2^(h+2))=sourceCost h := by
    unfold sourceCost
    have p : (2:Nat)^(h+6)=16*2^(h+2) := by
      rw [show h+6=(h+2)+4 by omega,Nat.pow_add]
      ac_rfl
    have q : (2:Nat)^(h+2)≤3^(h+2) := Nat.pow_le_pow_left (by decide) _
    rw [p]
    omega
  rw [eY, show 1+(h+2)=h+3 by omega, show 5+(h+(β+2))=h+7+β by omega] at oy
  rw [eS, show 3+(h+2)=h+5 by omega, show 4+(h+1+(β+2))=h+7+β by omega] at ss
  exact ⟨β,by omega,oy,ss⟩

theorem historical_meeting {N w Y S j sy BY i ss BS h : Nat}
    (original : Segment N Y j sy BY) (source : Segment w S i ss BS)
    (pair : Y=9*S+4) (five : 3*Y+1=32*step Y) (run : Ones (step Y) h)
    (two : 3*orbit (step Y) h+1=4*orbit (step Y) (h+1)) :
    ∃ β, 0<β ∧
      Segment N (orbit (step Y) (h+2)) (j+(h+3)) (sy+(h+7+β))
        (3^(h+3)*BY+originalCost h*2^sy) ∧
      Segment w (orbit (step Y) (h+2)) (i+(h+5)) (ss+(h+7+β))
        (3^(h+5)*BS+sourceCost h*2^ss) := by
  obtain ⟨β,hβ,oy,sw⟩ := local_tails pair five run two
  exact ⟨β,hβ,transport original oy,transport source sw⟩

private theorem orbit_one (i : Nat) : orbit 1 i=1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change step (orbit 1 i)=1
    rw [ih]
    change oddPart 4=1
    exact (oddPart_quadruple 1).trans (oddPart_of_odd (by decide))

theorem closes_under_IH {N w Y S j sy BY i ss BS h : Nat}
    (original : Segment N Y j sy BY) (source : Segment w S i ss BS)
    (paid : 0<w ∧ w%2=1 ∧ w<N)
    (pair : Y=9*S+4) (five : 3*Y+1=32*step Y) (run : Ones (step Y) h)
    (two : 3*orbit (step Y) h+1=4*orbit (step Y) (h+1))
    (IH : ∀ x : Nat, 0<x → x%2=1 → x<N → ∃ k, orbit x k=1) :
    ∃ k, orbit N k=1 := by
  obtain ⟨_,_,oy,sw⟩ := historical_meeting original source pair five run two
  obtain ⟨k,hk⟩ := IH w paid.1 paid.2.1 paid.2.2
  have meet := (A2Header.physical_endpoint oy.physical).trans
    (A2Header.physical_endpoint sw.physical).symm
  refine ⟨(j+(h+3))+k,?_⟩
  rw [orbit_add,meet,←orbit_add,Nat.add_comm (i+(h+5)) k,orbit_add,hk,orbit_one]

end CollatzCharacterBridge.A2FiveTwo
