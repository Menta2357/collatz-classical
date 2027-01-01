import A2CertifiedLanding

namespace CollatzCharacterBridge.Q81BreakTwoCapture

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

private theorem cancel_three (r x v : Nat) (h : 3*x=2^r*v) :
    ∃ u : Nat, x=2^r*u := by
  induction r generalizing x v with
  | zero => exact ⟨x,by simp⟩
  | succ r ih =>
    have he : 3*x=2*(2^r*v) := by rw [h,Nat.pow_succ]; ac_rfl
    have hx : x=2*(x/2) := by omega
    have hh : 3*(x/2)=2^r*v := by
      apply Nat.mul_left_cancel (by decide : 0<2)
      calc
        _ = 3*(2*(x/2)) := by ac_rfl
        _ = 3*x := congrArg (fun q : Nat => 3*q) hx.symm
        _ = _ := he
    obtain ⟨u,hu⟩ := ih (x/2) v hh
    refine ⟨u,?_⟩
    rw [hx,hu,Nat.pow_succ]
    ac_rfl

private theorem cancel_three_power (r a x v : Nat) (h : 3^a*x=2^r*v) :
    ∃ u : Nat, x=2^r*u := by
  induction a generalizing x v with
  | zero => exact ⟨v,by simpa only [Nat.pow_zero,Nat.one_mul] using h⟩
  | succ a ih =>
    have he : 3*(3^a*x)=2^r*v := by
      calc
        _ = 3^(a+1)*x := by rw [Nat.pow_succ]; ac_rfl
        _ = _ := h
    obtain ⟨y,hy⟩ := cancel_three r (3^a*x) v he
    exact ih x y hy

private theorem two_pow_mod_nine (r : Nat) :
    2^r%9=1 ∨ 2^r%9=2 ∨ 2^r%9=4 ∨
      2^r%9=8 ∨ 2^r%9=7 ∨ 2^r%9=5 := by
  induction r with
  | zero => exact Or.inl rfl
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h|h|h|h|h <;> rw [h] <;> omega

private theorem nine_divides_right {r u : Nat} (h : (2^r*u)%9=0) : u%9=0 := by
  have hr := two_pow_mod_nine r
  rw [Nat.mul_mod] at h
  rcases hr with a|a|a|a|a|a <;> rw [a] at h <;> omega

/-- A physical valuation-two rupture reconstructs the exact odd cofactor
    of the preceding valuation-one bank. -/
theorem run_parameters_two (X r U R : Nat) (ones : Ones X r)
    (atU : orbit X r=U) (breakTwo : Segment U R 1 2 1) :
    ∃ u : Nat, 0<u ∧ u%2=1 ∧ X+1=2^(r+1)*u ∧ U+1=2*3^r*u := by
  have hphase : U%8=1 := by
    have ho : R%2=1 := by
      rw [←A2Header.physical_endpoint breakTwo.physical]
      exact step_odd U
    have factor : 3*U+1=4*R := breakTwo.book.symm
    omega
  have hb := FixedSourceRun.ones_balanced X r ones
  rw [atU] at hb
  have hz : U+1=2*((U+1)/2) := by omega
  have hd : 3^r*(X+1)=2^(r+1)*((U+1)/2) := by
    calc
      _ = 2^r*(U+1) := hb.symm
      _ = 2^r*(2*((U+1)/2)) := congrArg (fun a : Nat => 2^r*a) hz
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  obtain ⟨u,hu⟩ := cancel_three_power (r+1) r (X+1) ((U+1)/2) hd
  have hup : 0<u := by
    by_cases hn : 0<u
    · exact hn
    · have he : u=0 := by omega
      rw [he,Nat.mul_zero] at hu
      omega
  have hze : U+1=2*3^r*u := by
    apply Nat.mul_left_cancel (Nat.pow_pos (by decide) : 0<2^r)
    calc
      _ = 3^r*(X+1) := hb
      _ = 3^r*(2^(r+1)*u) := by rw [hu]
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have hze' : U+1=2*(3^r*u) := by simpa only [Nat.mul_assoc] using hze
  have hoddProduct : (3^r*u)%2=1 := by omega
  have hoddPower : 3^r%2=1 := by simp [Nat.pow_mod]
  have hm := Nat.mul_mod (3^r) u 2
  rw [hoddPower] at hm
  have huo : u%2=1 := by simpa only [Nat.one_mul,Nat.mod_mod,hoddProduct] using hm.symm
  exact ⟨u,hup,huo,hu,hze⟩

/-- The Q81 phase supplies the factor nine; valuation two supplies the
    oddness. No congruence of the source is assumed. -/
theorem q81_cofactor (X r U R : Nat) (phase : X%9=8)
    (ones : Ones X r) (atU : orbit X r=U)
    (breakTwo : Segment U R 1 2 1) :
    ∃ t : Nat, 0<t ∧ t%2=1 ∧ X+1=2^(r+1)*9*t ∧
      U+1=2*3^r*9*t := by
  obtain ⟨u,hu,odd,shape,finish⟩ := run_parameters_two X r U R ones atU breakTwo
  have hdiv : (2^(r+1)*u)%9=0 := by rw [←shape]; omega
  have h9 := nine_divides_right hdiv
  let t := u/9
  have ht : u=9*t := by dsimp [t]; omega
  have tp : 0<t := by omega
  have to : t%2=1 := by omega
  refine ⟨t,tp,to,?_,?_⟩
  · rw [ht] at shape
    simpa only [Nat.mul_assoc] using shape
  · rw [ht] at finish
    simpa only [Nat.mul_assoc] using finish

private theorem edge {x y a : Nat} (hx : 0<x) (hxo : x%2=1)
    (hy : 0<y) (hyo : y%2=1) (ha : 0<a)
    (h : 3*x+1=2^a*y) : Segment x y 1 a 1 :=
  ⟨A2Header.Physical.edge hx hxo hy hyo ha h,h.symm⟩

def originalCost (r : Nat) : Nat := 27*3^r+250*2^r
def sourceCost (r : Nat) : Nat := 81*3^(r+1)+250*2^(r+1)

private theorem original_cost_identity (r : Nat) :
    3*(3*(3*(3^r-2^r)+2^r)+2^(r+2))+2^(r+8)=originalCost r := by
  have order : 2^r≤3^r := Nat.pow_le_pow_left (by decide) r
  have p2 : 2^(r+2)=4*2^r := by
    rw [Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  have p8 : 2^(r+8)=256*2^r := by
    rw [Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  rw [p2,p8]
  simp only [originalCost]
  omega

private theorem source_cost_identity (r : Nat) :
    3*(3*(3*(3*(3^(r+1)-2^(r+1))+2^(r+1))+2^(r+5))+2^(r+6))+
      2^(r+7)=sourceCost r := by
  have order : 2^(r+1)≤3^(r+1) := Nat.pow_le_pow_left (by decide) (r+1)
  have p5 : 2^(r+5)=16*2^(r+1) := by
    rw [show r+5=(r+1)+4 by omega,Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  have p6 : 2^(r+6)=32*2^(r+1) := by
    rw [show r+6=(r+1)+5 by omega,Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  have p7 : 2^(r+7)=64*2^(r+1) := by
    rw [show r+7=(r+1)+6 by omega,Nat.pow_add]
    simp only [Nat.reducePow]
    ac_rfl
  rw [p5,p6,p7]
  simp only [sourceCost]
  omega

private theorem reach_six_algebra {U R Y V : Nat}
    (hU : U+1=6*V) (hR : 3*U+1=4*R)
    (hY : 3*R+1=64*Y) : 128*Y+1=27*V := by omega

private theorem extract_P {Y V : Nat} (h : 128*Y+1=27*V) :
    8*((3*V-1)/8)+1=3*V := by omega

private theorem P_book {P Y V : Nat} (hY : 128*Y+1=27*V)
    (hP : 8*P+1=3*V) : 9*P+1=16*Y := by omega

private theorem P_phase {P Y : Nat} (h : 9*P+1=16*Y) : P%16=7 := by omega

private theorem P_positive {P V : Nat} (vp : 0<V)
    (hP : 8*P+1=3*V) : 0<P := by omega

private theorem P_odd {P : Nat} (phase : P%16=7) : P%2=1 := by omega

private theorem A_data {P A : Nat} (phase : P%16=7)
    (defA : A=(3*P+1)/2) : 2*A=3*P+1 ∧ 0<A ∧ A%2=1 := by omega

private theorem P_to_Z {P A Y Z : Nat} (hP : 9*P+1=16*Y)
    (hA : 2*A=3*P+1) (hZ : Z=4*Y+1) : 3*A+1=2*Z := by omega

private theorem Z_data {Y Z : Nat} (h : Z=4*Y+1) : 0<Z ∧ Z%2=1 := by omega

private theorem F_data {V F P : Nat} (vp : 0<V)
    (hF : F=2*V-1) (hP : 8*P+1=3*V) :
    0<F ∧ F%2=1 ∧ 3*F+1=16*P := by omega

private theorem seed_data {a w : Nat} (ha : 0<a)
    (hw : w=2*a-1) : 0<w ∧ w%2=1 := by omega

private theorem source_less {N X w : Nat} (height : X<4*N)
    (credit : 9*(w+1)=2*(X+1)) : w<N := by omega

private theorem source_formula {X w : Nat}
    (credit : 9*(w+1)=2*(X+1)) : w=2*(X+1)/9-1 := by omega

set_option maxHeartbeats 100000

/-- Conditional physical capture after the Q81 phase. The valuation six
    is the supplied physical edge, while every edge of the source is
    constructed from the same odd cofactor and the terminal factor. -/
theorem local_capture {N X R Y T r b : Nat}
    (positiveX : 0<X) (oddX : X%2=1) (height : X<4*N)
    (phase : X%9=8) (ones : Ones X r)
    (breakTwo : Segment (orbit X r) R 1 2 1)
    (six : Segment R Y 1 6 1)
    (last : Segment Y T 1 b 1) (hb : 1≤b) :
    ∃ w : Nat, 0<w ∧ w%2=1 ∧ w<N ∧
      w=2*(X+1)/9-1 ∧
      Segment X T (r+3) (r+8+b) (originalCost r) ∧
      Segment w T (r+5) (r+9+b) (sourceCost r) := by
  obtain ⟨t,tp,to,shape,finish⟩ :=
    q81_cofactor X r (orbit X r) R phase ones rfl breakTwo
  let V := 3^(r+1)*t
  let w := 2^(r+2)*t-1
  let F := 2*V-1
  let P := (3*V-1)/8
  let A := (3*P+1)/2
  let Z := 4*Y+1
  have vp : 0<V := Nat.mul_pos (Nat.pow_pos (by decide)) tp
  have scaleV : 3^(r+1)*t=3*(3^r*t) := by rw [Nat.pow_succ]; ac_rfl
  have finishV : orbit X r+1=6*V := by
    dsimp only [V]
    rw [scaleV]
    calc
      _ = 2*3^r*9*t := finish
      _ = (2*9)*(3^r*t) := by ac_rfl
      _ = (6*3)*(3^r*t) := by rfl
      _ = 6*(3*(3^r*t)) := by ac_rfl
  have hbreak : 3*orbit X r+1=4*R := by
    simpa only [Nat.pow_one,Nat.reducePow] using breakTwo.book.symm
  have hsix : 3*R+1=64*Y := by
    simpa only [Nat.pow_one,Nat.reducePow] using six.book.symm
  have hY : 128*Y+1=27*V := reach_six_algebra finishV hbreak hsix
  have hP : 8*P+1=3*V := extract_P hY
  have ppos : 0<P := P_positive vp hP
  have pbook : 9*P+1=16*Y := P_book hY hP
  have pphase : P%16=7 := P_phase pbook
  have po : P%2=1 := P_odd pphase
  have adata : 2*A=3*P+1 ∧ 0<A ∧ A%2=1 := A_data pphase rfl
  have hA := adata.1
  have ap := adata.2.1
  have ao := adata.2.2
  have hpz : 3*A+1=2*Z := P_to_Z pbook hA rfl
  have zdata : 0<Z ∧ Z%2=1 := Z_data rfl
  have zp := zdata.1
  have zo := zdata.2
  have hYpos : 0<Y := by
    rw [←A2Header.physical_endpoint six.physical]
    exact step_pos R
  have hYodd : Y%2=1 := by
    rw [←A2Header.physical_endpoint six.physical]
    exact step_odd R
  have hTpos : 0<T := by
    rw [←A2Header.physical_endpoint last.physical]
    exact step_pos Y
  have hTodd : T%2=1 := by
    rw [←A2Header.physical_endpoint last.physical]
    exact step_odd Y
  have hwscale : 2^(r+2)*t=2*(2^(r+1)*t) := by
    rw [show r+2=(r+1)+1 by omega,Nat.pow_succ]
    ac_rfl
  have hbase : 0<2^(r+1)*t := Nat.mul_pos (Nat.pow_pos (by decide)) tp
  have wdata : 0<w ∧ w%2=1 := seed_data hbase (by dsimp only [w]; rw [hwscale])
  have wp := wdata.1
  have wo := wdata.2
  have wcredit : 9*(w+1)=2*(X+1) := by
    dsimp only [w]
    rw [hwscale]
    have shape' : X+1=9*(2^(r+1)*t) := by
      rw [shape]
      ac_rfl
    omega
  have wsmall : w<N := source_less height wcredit
  have wformula : w=2*(X+1)/9-1 := source_formula wcredit
  have fdata : 0<F ∧ F%2=1 ∧ 3*F+1=16*P := F_data vp rfl hP
  have fp := fdata.1
  have fo := fdata.2.1
  have fbook := fdata.2.2
  have hlast : 3*Y+1=2^b*T := by
    simpa only [Nat.pow_one] using last.book.symm
  have zlast : 3*Z+1=2^(b+2)*T := by
    have power : 2^(b+2)*T=4*(2^b*T) := by
      rw [Nat.pow_add]
      simp only [Nat.reducePow]
      ac_rfl
    rw [power,←hlast]
    dsimp only [Z]
    omega
  have frun : orbit w (r+1)=F ∧ Ones w (r+1) := by
    have raw := FixedSourceRun.ones_prefix (r+1) t tp
    have hw : w=2^((r+1)+1)*t-1 := by
      dsimp only [w]
    have hf : F=2*3^(r+1)*t-1 := by dsimp only [F,V]; ac_rfl
    rw [←hw,←hf] at raw
    exact raw
  have origRun := A2HalfAdaptive.ones_segment X r positiveX oddX ones
  have sourceRun := A2HalfAdaptive.ones_segment w (r+1) wp wo frun.2
  rw [frun.1] at sourceRun
  have fedge : Segment F P 1 4 1 :=
    edge fp fo ppos po (by decide) (by simpa only [Nat.reducePow] using fbook)
  have aedge : Segment P A 1 1 1 :=
    edge ppos po ap ao (by decide) (by simpa only [Nat.pow_one] using hA.symm)
  have zedge : Segment A Z 1 1 1 :=
    edge ap ao zp zo (by decide) (by simpa only [Nat.pow_one] using hpz)
  have lastSource : Segment Z T 1 (b+2) 1 :=
    edge zp zo hTpos hTodd (by omega) zlast
  have original := compose (compose (compose origRun breakTwo) six) last
  have source := compose (compose (compose (compose sourceRun fedge) aedge) zedge) lastSource
  refine ⟨w,wp,wo,wsmall,wformula,?_,?_⟩
  · simpa only [Nat.pow_one,Nat.mul_one,show r+1+1+1=r+3 by omega,
      show r+2+6+b=r+8+b by omega,original_cost_identity] using original
  · simpa only [Nat.pow_one,Nat.mul_one,show r+1+1+1+1+1=r+5 by omega,
      show r+1+4+1+1+(b+2)=r+9+b by omega,source_cost_identity] using source

def absoluteCost (S B r : Nat) : Nat :=
  3^(r+3)*(3^6*B+2^S*1993)+2^(S+11)*originalCost r

private theorem connector_bounds {N Q X : Nat} (lower : 8*N≤Q)
    (upper : Q<9*N) (book : 2048*X=729*Q+1993) :
    0<X ∧ X<4*N ∧ X%9=8 := by
  have residue := congrArg (fun n : Nat => n%9) book
  change (2048*X)%9=(729*Q+1993)%9 at residue
  rw [Nat.mul_mod 2048 X 9,Nat.add_mod (729*Q) 1993 9,
    Nat.mul_mod 729 Q 9] at residue
  simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_add] at residue
  refine ⟨by omega,by omega,?_⟩
  clear book lower upper
  omega

/-- The Q81 band and its original history are retained at the same N.
    The producer must supply the actual valuation-six edge; the terminal
    b edge is physical and positive. -/
theorem capture_from_Q81 {N Q X R Y T j S B r b : Nat}
    (positiveN : 0<N) (oddN : N%2=1)
    (lower : 8*N≤Q) (upper : Q<9*N)
    (origin : Segment N Q j S B)
    (head : Segment Q X 6 11 1993)
    (ones : Ones X r)
    (breakTwo : Segment (orbit X r) R 1 2 1)
    (six : Segment R Y 1 6 1)
    (last : Segment Y T 1 b 1) (hb : 1≤b) :
    ∃ w : Nat, 0<w ∧ w%2=1 ∧ w<N ∧
      w=2*(X+1)/9-1 ∧
      Segment N T (j+r+9) (S+r+19+b) (absoluteCost S B r) ∧
      Segment w T (r+5) (r+9+b) (sourceCost r) ∧
      A2CertifiedLanding.PaidMeeting N := by
  have atQ := A2Header.physical_endpoint origin.physical
  have qp : 0<Q := by rw [←atQ]; exact orbit_pos N positiveN j
  have qo : Q%2=1 := by rw [←atQ]; exact orbit_odd N oddN j
  have atX := A2Header.physical_endpoint head.physical
  have hbook : 2048*X=729*Q+1993 := by
    simpa only [Nat.reducePow] using head.book
  obtain ⟨xp,height,phase⟩ := connector_bounds lower upper hbook
  have xo : X%2=1 := by rw [←atX]; exact orbit_odd Q qo 6
  obtain ⟨w,wp,wo,ws,wform,localTail,source⟩ :=
    local_capture xp xo height phase ones breakTwo six last hb
  have first := compose origin head
  have fullRaw := compose first localTail
  have full : Segment N T (j+r+9) (S+r+19+b) (absoluteCost S B r) := by
    simpa only [absoluteCost,show j+6+(r+3)=j+r+9 by omega,
      show S+11+(r+8+b)=S+r+19+b by omega] using fullRaw
  have atT := A2Header.physical_endpoint last.physical
  have tp : 0<T := by rw [←atT]; exact step_pos Y
  have to : T%2=1 := by rw [←atT]; exact step_odd Y
  have paid : A2CertifiedLanding.PaidMeeting N :=
    ⟨w,T,j+r+9,S+r+19+b,absoluteCost S B r,
      r+5,r+9+b,sourceCost r,wp,wo,ws,tp,to,full,source⟩
  exact ⟨w,wp,wo,ws,wform,full,source,paid⟩

end CollatzCharacterBridge.Q81BreakTwoCapture


