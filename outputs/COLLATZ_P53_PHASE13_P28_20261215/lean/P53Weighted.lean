import CollatzResidualBase0Rank0P53Block1365

/-! A common quantitative rank for the indicated P53 calls.
The premise Selector is open. The old exterior is never assumed.
The arithmetic calls below do not assert that every index has such a call. -/
namespace P53Weighted

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563Clock (Live)
open A1563P28Chain112 (Clean eligible)
open A11OrderedRestoration (JointHit Admitted)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open P53Block1365 (Block c d good sibling u v w)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def weight (i : Nat) : Nat :=
  if i%2048 = 683 then (if i%108 = 19 then 1048576 else 256)
  else if i%2048 = 1365 then 64 else 1

def rank (i : Nat) : Nat := weight i * (2*i+1)
def Down (i j : Nat) : Prop := 4096 * rank j < 729 * rank i

theorem lower {i j : Nat} (h : Down i j) : rank j < rank i := by
  unfold Down at h
  omega

theorem comp {i j k : Nat} (h : Down i j) (g : Down j k) : Down i k := by
  unfold Down at *
  omega

theorem positive (i : Nat) : 0 < rank i := by
  unfold rank weight
  split <;> split <;> omega

/-- All obligations in the preceding statement, as an index predicate only. -/
def Stock (i : Nat) : Prop := Admitted i ∧ ¬(Old i ∨ Added i)
def Need (i : Nat) : Prop := Stock i ∧ ¬Block i
def IH (i : Nat) : Prop := ∀ j, Stock j → Down i j → Transfer j
def Step (i : Nat) : Prop := IH i → Transfer i
def Selector : Prop := ∀ i, Need i → Step i

private theorem fromBounds (i j lo hi : Nat) (a : lo ≤ weight i) (b : weight j ≤ hi)
    (margin : 4096 * (hi*(2*j+1)) < 729 * (lo*(2*i+1))) : Down i j :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*j+1) b))
    (Nat.lt_of_lt_of_le margin (Nat.mul_le_mul_left 729 (Nat.mul_le_mul_right (2*i+1) a)))

private theorem w683 {i : Nat} (h : i%2048 = 683) : 256 ≤ weight i := by
  simp only [weight,if_pos h]
  split <;> decide

private theorem standard {i : Nat} (h : i%2048 ≠ 683) (g : i%2048 ≠ 1365) :
    weight i ≤ 1 := by simp [weight,h,g]

private theorem w1365 {i : Nat} (h : i%2048 = 1365) : weight i = 64 := by
  simp [weight,h]

private theorem from1365 {i j : Nat} (h : i%2048 = 1365) (g : P53Block1365.Safe j)
    (m : 4096 * (2*j+1) < 729 * (64*(2*i+1))) : Down i j := by
  refine fromBounds i j 64 1 (Nat.le_of_eq (w1365 h).symm) ?_ ?_
  · exact standard (fun e => g.2 (.inl e)) (fun e => g.2 (.inr (.inl e)))
  · simpa only [Nat.one_mul] using m

theorem down771 (t : Nat) : Down (c t) (d t) := by
  refine from1365 ?_ (P53Block1365.safe t).1 ?_
  · unfold c; omega
  · unfold c d; omega

theorem downThree (t : Nat) :
    Down (sibling t) (u t) ∧ Down (sibling t) (v t) ∧ Down (sibling t) (w t) := by
  have h : sibling t % 2048 = 1365 := by unfold sibling; omega
  obtain ⟨_,hu,hv,hw⟩ := P53Block1365.safe t
  refine ⟨from1365 h hu ?_, from1365 h hv ?_, from1365 h hw ?_⟩
  all_goals unfold sibling; simp only [u,v,w]; omega

theorem larger (t : Nat) : sibling t < v t ∧ sibling t < w t := by
  unfold sibling v w
  omega

private theorem admissible {i : Nat} (cl : Clean i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) :
    Live i ∧ ¬(Old i ∨ Added i) := by
  have el := eligible i cl
  rcases cl with ⟨odd,-,-,-,n15,n17,n45,n103,n54,n205,n343,n443,n797,n1387,n1431,n1563,n1917⟩
  have prior := A7971387.priorNo54 i odd el n15 nd (by omega) n103 n54
    (fun hit => n17 (Base0Corte58Q12.removed58Phase hit))
  have nj : ¬JointHit i := by
    rintro (h1431 | h1917 | h1387)
    · exact n1431 (CollatzResidualBase0Rank0A111431.support h1431)
    · exact n1917 h1917
    · exact n1387 h1387
  have no797 : ¬Phase797 i := fun e => n797 e
  have n38 : ¬A1563R38.Hit i := fun h => n1563 (A1563R38.support h)
  refine ⟨⟨⟨prior,nf,n443,n205,n343,n38⟩,nj,no797⟩,?_⟩
  rintro ((((core | (((hit | row) | h4) | h36)) | (p34 | j33)) | j49) | (p28 | q37))
  · exact core.elim nj no797
  · exact n1563 (A1563Clock.support hit)
  · exact n1563 (A1563Cut47.support row)
  · exact n1563 (A1563H4.support h4)
  · exact n1563 (A1563Cut36.support h36)
  · exact n1563 (A1563Cut34.support p34)
  · exact n1563 (A1563P53J33Adapter.support j33)
  · exact n1563 (A1563J49.support j49)
  · obtain ⟨t,h,d0,rfl,_,_,_⟩ := p28
    exact n1563 (A1563P28Chain119.support t)
  · exact n1563 (A1563Q37.support q37)

private theorem payAt {j : Nat} (cl : Clean j) (atPoint : Stock j → Transfer j) :
    Transfer j := by
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer j direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  obtain ⟨hl,hn⟩ := admissible cl direct fav
  exact atPoint ⟨hl.1,hn⟩

private theorem pay {i j : Nat} (ih : IH i) (cl : Clean j) (h : Down i j) :
    Transfer j := payAt cl (fun s => ih j s h)

theorem blockStep {i : Nat} (h : Block i) : Step i := by
  have eq : i = P53Block1365.base (i/1048576) := by
    unfold Block at h; unfold P53Block1365.base; omega
  rcases P53Block1365.coverage (i/1048576) with hc | hg | hs
  · rw [eq.trans hc]
    intro ih
    exact (P53Block1365.sourceEquiv _).mpr (pay ih (P53Block1365.safe _).1.1 (down771 _))
  · rw [eq.trans hg]
    exact fun _ => P53Block1365.direct22 _
  · rw [eq.trans hs]
    intro ih
    obtain ⟨hu,hv,hw⟩ := downThree (i/1048576/4)
    obtain ⟨_,su,sv,sw⟩ := P53Block1365.safe (i/1048576/4)
    exact P53Block1365.threeSources _ (pay ih su.1 hu) (pay ih sv.1 hv) (pay ih sw.1 hw)

theorem selector_suffices (rule : Selector) :
    CollatzResidualBase0Rank0P53Block1365.Remaining0 := by
  have all : ∀ n i, rank i = n → Stock i → Transfer i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i eq hn
      have step : Step i := by
        by_cases hit : Block i
        · exact blockStep hit
        · exact rule i ⟨hn,hit⟩
      apply step
      intro j hj d0
      exact ih (rank j) (eq ▸ lower d0 : rank j < n) j rfl hj
  intro i h1 h2 h3 h4 h5 h6 he
  exact all (rank i) i rfl ⟨⟨h1,h2,h3,h4,h5,h6⟩,fun e => he (Or.inr e)⟩

/-- Only the forward direction of this equivalence assumes universal convergence. -/
theorem convergence_iff_selector : (∀ n : Nat, 0 < n → Converges n) ↔ Selector := by
  constructor
  · intro hc i hi _
    obtain ⟨⟨⟨h1,h2,h3,h4,h5,h6⟩,he⟩,hb⟩ := hi
    exact CollatzResidualBase0Rank0P53Block1365.convergence_iff_remaining.mp hc
      i h1 h2 h3 h4 h5 h6 (fun e => e.elim hb he)
  · intro rule
    exact CollatzResidualBase0Rank0P53Block1365.convergence_iff_remaining.mpr
      (selector_suffices rule)

def left (t : Nat) := 2731+4096*t
def right (t : Nat) := 683+4096*t
def mid (t : Nat) := 1365+2048*t
def side (t : Nat) := 341+2048*t
def back (t : Nat) := 121+729*t

theorem half (t : Nat) : Down (left t) (mid t) := by
  refine fromBounds _ _ 256 64 (w683 ?_) (Nat.le_of_eq (w1365 ?_)) ?_
  · unfold left; omega
  · unfold mid; omega
  · unfold left mid; omega

theorem lateral (t : Nat) : Down (right t) (side t) := by
  refine fromBounds _ _ 256 1 (w683 ?_) (standard ?_ ?_) ?_
  · unfold right; omega
  · unfold side; omega
  · unfold side; omega
  · unfold right side; omega

theorem recur (t : Nat) : Down (right t) (back t) := by
  have mod : back t%108 ≠ 19 := by unfold back; omega
  have wb : weight (back t) ≤ 256 := by
    simp only [weight, if_neg mod]
    split
    · decide
    · split <;> decide
  refine fromBounds _ _ 256 256 (w683 ?_) wb ?_
  · unfold right; omega
  · unfold right back; omega

private theorem pathConv {x y k o b : Nat} {s : String} (p : Path x k y o b s) :
    Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem meeting {x y z k l o p b e : Nat} {s t : String}
    (a : Path x k z o b s) (d0 : Path y l z p e t) :
    Converges x ↔ Converges y :=
  (pathConv a).trans (pathConv d0).symm

private theorem leftX (t : Nat) :
    Path (X (left t)) 4 (4610+6912*t) 2 5 "OOEE" := by
  have p : Path 8195 4 4610 2 5 "OOEE" := by unfold Path; decide +kernel
  rw [show X (left t) = 8195+12288*t by unfold X left; omega]
  exact liftAffine (z:=768) p (by decide) (by decide) t

private theorem midX (t : Nat) :
    Path (X (mid t)) 3 (4610+6912*t) 2 7 "OEO" := by
  have p : Path 4097 3 4610 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show X (mid t) = 4097+6144*t by unfold X mid; omega]
  exact liftAffine (z:=768) p (by decide) (by decide) t

private theorem leftY (t : Nat) :
    Path (Y (left t)) 12 (4376+6561*t) 5 1145 "OEEOOEOEEOEE" := by
  have p : Path 73757 12 4376 5 1145 "OEEOOEOEEOEE" := by unfold Path; decide +kernel
  rw [show Y (left t) = 73757+110592*t by unfold Y left; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

private theorem midY (t : Nat) :
    Path (Y (mid t)) 11 (4376+6561*t) 5 1423 "OOEOEEOEEEO" := by
  have p : Path 36875 11 4376 5 1423 "OOEOEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (mid t) = 36875+55296*t by unfold Y mid; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

private theorem rightX (t : Nat) :
    Path (X (right t)) 4 (1154+6912*t) 2 5 "OOEE" := by
  have p : Path 2051 4 1154 2 5 "OOEE" := by unfold Path; decide +kernel
  rw [show X (right t) = 2051+12288*t by unfold X right; omega]
  exact liftAffine (z:=768) p (by decide) (by decide) t

private theorem sideX (t : Nat) :
    Path (X (side t)) 3 (1154+6912*t) 2 7 "OEO" := by
  have p : Path 1025 3 1154 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show X (side t) = 1025+6144*t by unfold X side; omega]
  exact liftAffine (z:=768) p (by decide) (by decide) t

private theorem rightY (t : Nat) :
    Path (Y (right t)) 12 (3287+19683*t) 6 5483 "OEEOOEOEEOEO" := by
  have p : Path 18461 12 3287 6 5483 "OEEOOEOEEOEO" := by unfold Path; decide +kernel
  rw [show Y (right t) = 18461+110592*t by unfold Y right; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

private theorem sideY (t : Nat) :
    Path (Y (side t)) 11 (365+2187*t) 4 133 "OOEOEEOEEEE" := by
  have p : Path 9227 11 365 4 133 "OOEOEEOEEEE" := by unfold Path; decide +kernel
  rw [show Y (side t) = 9227+55296*t by unfold Y side; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

theorem leftStep (t : Nat) (cl : Clean (mid t)) : Step (left t) := by
  intro ih hx
  have h := pay ih cl (half t) ((meeting (leftX t) (midX t)).mp hx)
  exact (meeting (midY t) (leftY t)).mp h

theorem rightStep (t : Nat) (sb : Clean (side t)) (si : Clean (back t)) : Step (right t) := by
  intro ih hx
  have hy := pay ih sb (lateral t) ((meeting (rightX t) (sideX t)).mp hx)
  have he : Converges (X (back t)) := by
    rw [show X (back t) = 365+2187*t by unfold X back; omega]
    exact (pathConv (sideY t)).mp hy
  have hf := pay ih si (recur t) he
  rw [show Y (back t) = 3287+19683*t by unfold Y back; omega] at hf
  exact (pathConv (rightY t)).mpr hf

/-- Each call to this premise is outside the three sectors and decreases rank. -/
def ExternalIH (i : Nat) : Prop :=
  ∀ j, Stock j → ¬P53Block1365.Mask j → Down i j → Transfer j

theorem mixed (t n z : Nat) (hx : back t = left n) (hc : mid n = sibling z)
    (sb : Clean (side t)) (ih : ExternalIH (right t)) : Transfer (right t) := by
  have ext : ∀ j, P53Block1365.Safe j → Down (right t) j → Transfer j :=
    fun j s h => payAt s.1 (fun stock => ih j stock s.2 h)
  have h1 := recur t
  rw [hx] at h1
  have h2 := comp h1 (half n)
  rw [hc] at h2
  obtain ⟨_,su,sv,sw⟩ := P53Block1365.safe z
  obtain ⟨ru,rv,rw0⟩ := downThree z
  have pc := P53Block1365.threeSources z (ext _ su (comp h2 ru))
    (ext _ sv (comp h2 rv)) (ext _ sw (comp h2 rw0))
  rw [← hc] at pc
  have px : Transfer (left n) := fun h =>
    (meeting (midY n) (leftY n)).mp (pc ((meeting (leftX n) (midX n)).mp h))
  rw [← hx] at px
  have sm : ¬P53Block1365.Mask (side t) := by unfold P53Block1365.Mask side; omega
  intro ha
  have hy := ext _ ⟨sb,sm⟩ (lateral t) ((meeting (rightX t) (sideX t)).mp ha)
  have he := (pathConv (sideY t)).mp hy
  rw [← show X (back t) = 365+2187*t by unfold X back; omega] at he
  have hf := px he
  rw [show Y (back t) = 3287+19683*t by unfold Y back; omega] at hf
  exact (pathConv (rightY t)).mpr hf

theorem mixedControl : ExternalIH 172965241515 → Transfer 172965241515 :=
  mixed 42227842 7515648 3669 (by rfl) (by rfl) (by unfold Clean side; decide)

/-- A mixed chain with an increasing last index. -/
theorem mixedExample :
    Down 172965241515 30784096939 ∧ Down 30784096939 15392048469 ∧
    Down 15392048469 92352290827 ∧ 15392048469 < 92352290827 := by
  exact ⟨recur 42227842,half 7515648,(downThree 3669).2.2,(larger 3669).2⟩

/-- Only arithmetic for these rows. Their orbit identifications are replayed separately. -/
structure Row where
  a : Nat
  d : Nat
  b : Nat
  e : Nat

def checked (r : Row) : Bool :=
  let lo := if r.a%2048 = 683 ∧ r.a%108=19 ∧ r.d%108=0 then 1048576
    else if r.a%2048=683 then 256 else 1
  let hi := if r.b%2048=1365 then 64 else 1
  decide (r.d%2048=0 ∧ r.e%2048=0 ∧ r.b%2048≠683 ∧
    4096*(hi*(2*r.b+1)) < 729*(lo*(2*r.a+1)) ∧ 4096*hi*r.e ≤ 729*lo*r.d)

theorem rowDown (r : Row) (h : checked r = true) (t : Nat) :
    Down (r.a+r.d*t) (r.b+r.e*t) := by
  let lo := if r.a%2048 = 683 ∧ r.a%108=19 ∧ r.d%108=0 then 1048576
    else if r.a%2048=683 then 256 else 1
  let hi := if r.b%2048=1365 then 64 else 1
  have hh : r.d%2048=0 ∧ r.e%2048=0 ∧ r.b%2048≠683 ∧
      4096*(hi*(2*r.b+1)) < 729*(lo*(2*r.a+1)) ∧ 4096*hi*r.e ≤ 729*lo*r.d :=
    of_decide_eq_true h
  obtain ⟨hd,he,hb,h0,h1⟩ := hh
  have pa : (r.a+r.d*t)%2048=r.a%2048 := by simp [Nat.add_mod,Nat.mul_mod,hd]
  have pb : (r.b+r.e*t)%2048=r.b%2048 := by simp [Nat.add_mod,Nat.mul_mod,he]
  refine fromBounds _ _ lo hi ?_ ?_ ?_
  · unfold lo
    split
    · next ht =>
      have pt : (r.a+r.d*t)%108=19 := by simp [Nat.add_mod,Nat.mul_mod,ht.2.2,ht.2.1]
      simp [weight,pa,pt,ht.1]
    · split
      · next hq => exact w683 (pa.trans hq)
      · next hq => simp [weight,pa,hq]; split <;> decide
  · simp [weight,hi,pb,hb]
  · have hs := Nat.mul_le_mul_right (2*t) h1
    rw [show 4096 * (hi*(2*(r.b+r.e*t)+1)) =
          4096*(hi*(2*r.b+1)) + 4096*hi*r.e*(2*t) by
           simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
           omega,
        show 729 * (lo*(2*(r.a+r.d*t)+1)) =
          729*(lo*(2*r.a+1)) + 729*lo*r.d*(2*t) by
           simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
           omega]
    exact Nat.add_lt_add_of_lt_of_le h0 hs

def rows : List Row := [
  /- A-b -/ ⟨64171,331776,912661,4718592⟩,
  /- A-c -/ ⟨64171,331776,2433763,12582912⟩,
  /- A-u -/ ⟨64171,331776,19470109,100663296⟩,
  /- D-u0_1 -/ ⟨285355,331776,4058389,4718592⟩,
  /- D-u0_2 -/ ⟨285355,331776,36525507,42467328⟩,
  /- D-u0_3 -/ ⟨285355,331776,2629836565,3057647616⟩,
  /- D-u0_4 -/ ⟨285355,331776,493094355,573308928⟩,
  /- D-u0_5 -/ ⟨285355,331776,48700675,56623104⟩,
  /- B-b -/ ⟨174763,331776,2485525,4718592⟩,
  /- B-cFirst -/ ⟨174763,331776,119305227,226492416⟩,
  /- B-cSecond -/ ⟨174763,331776,201327571,382205952⟩,
  /- B-u -/ ⟨174763,2985984,53024541,905969664⟩,
  /- B-u -/ ⟨506539,2985984,153687837,905969664⟩,
  /- B-uFirst -/ ⟨838315,2985984,7234876693,25769803776⟩,
  /- B-uSecond -/ ⟨838315,2985984,4578320407,16307453952⟩,
  /- B-uThird -/ ⟨838315,2985984,86818520323,309237645312⟩,
  /- B-u -/ ⟨1170091,2985984,355014429,905969664⟩,
  /- B-u -/ ⟨1501867,2985984,455677725,905969664⟩,
  /- B-u -/ ⟨1833643,2985984,556341021,905969664⟩,
  /- B-u -/ ⟨2165419,2985984,657004317,905969664⟩,
  /- B-u -/ ⟨2497195,2985984,757667613,905969664⟩,
  /- B-u -/ ⟨2828971,2985984,858330909,905969664⟩,
  /- A-b -/ ⟨230059,331776,3271957,4718592⟩,
  /- A-c -/ ⟨230059,331776,8725219,12582912⟩,
  /- A-u -/ ⟨230059,331776,69801757,100663296⟩,
  /- D-u0_1 -/ ⟨119467,331776,1699093,4718592⟩,
  /- D-u0_2 -/ ⟨119467,331776,15291843,42467328⟩,
  /- D-u0_3 -/ ⟨119467,331776,1101012757,3057647616⟩,
  /- D-u0_4 -/ ⟨119467,331776,206439891,573308928⟩,
  /- D-u0_5 -/ ⟨119467,331776,20389123,56623104⟩,
  /- B-b -/ ⟨8875,331776,126229,4718592⟩,
  /- B-cFirst -/ ⟨8875,331776,6059019,226492416⟩,
  /- B-cSecond -/ ⟨8875,331776,10224595,382205952⟩,
  /- B-u -/ ⟨8875,2985984,2692893,905969664⟩,
  /- B-u -/ ⟨340651,2985984,103356189,905969664⟩,
  /- B-u -/ ⟨672427,2985984,204019485,905969664⟩,
  /- B-u -/ ⟨1004203,2985984,304682781,905969664⟩,
  /- B-u -/ ⟨1335979,2985984,405346077,905969664⟩,
  /- B-u -/ ⟨1667755,2985984,506009373,905969664⟩,
  /- B-u -/ ⟨1999531,2985984,606672669,905969664⟩,
  /- B-uFirst -/ ⟨2331307,2985984,20119778581,25769803776⟩,
  /- B-uSecond -/ ⟨2331307,2985984,12732047383,16307453952⟩,
  /- B-uThird -/ ⟨2331307,2985984,241437342979,309237645312⟩,
  /- B-u -/ ⟨2663083,2985984,807999261,905969664⟩,
  /- T-s -/ ⟨7386217414482827930588211540762578219836754358898174701957927677264595065641856746519813497503090477413915,146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495936,2088775687908876477665730556364188782709542111775975133115924797904159799789162703394597062809651155447,41509564145257633635452333960889562811818659081779248958373386479134103780391304993683443816036036509696⟩,
  /- T-u -/ ⟨7386217414482827930588211540762578219836754358898174701957927677264595065641856746519813497503090477413915,146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495936,1188481991217863737503289208217173036147027691978674351206208584293577406720212695199649217484706522007,23618318489397133767384112372812861154040471941725552114673394454459811536309804629178114261540170366976⟩,
  /- T-gorig -/ ⟨7386217414482827930588211540762578219836754358898174701957927677264595065641856746519813497503090477413915,146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495936,2450526182362360351751392238820805594017893976837816651528542691732914516853830127457621,48698514802342568641099262633362099239758229876737049718071431673576695776014760478244864⟩,
  /- even1 -/ ⟨4779,18014398509481984,1569,5777633090469888⟩,
  /- even5 -/ ⟨21163,4722366482869645213696,1569,341163456359156416512⟩,
  /- even7 -/ ⟨4779,288230376151711744,7,457019805007872⟩]

theorem checkedRows : rows.length = 50 ∧ rows.all checked = true := by decide +kernel

theorem extraCalls (r : Row) (h : r ∈ rows) (t : Nat) :
    Down (r.a+r.d*t) (r.b+r.e*t) :=
  rowDown r (List.all_eq_true.mp checkedRows.2 r h) t

end P53Weighted
