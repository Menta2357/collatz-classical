import K16Rest28Q19Third29Union
namespace NexoThreeRepairFresh
open K16Rest28Q19AsyncDirectUnion
open Q19Second (org)
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Rest28Shadow34 (a ad m)


-- Local instantiation of the private exclusion helpers from K2 e12b7a9c.
private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega

private theorem cycles : ∀ k : Nat, orbit 1 k ≠ orbit 2 k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1=1+k by omega,orbit_add,orbit_add,
      show orbit 1 1=2 by decide,show orbit 2 1=1 by decide]
    exact Ne.symm ih

private theorem no_meeting_reverse {x y clock : Nat}
    (hx : orbit x clock=2) (hy : orbit y clock=1) (k : Nat) :
    orbit x k ≠ orbit y k := by
  intro h
  by_cases hk : k≤clock
  · have h' := congrArg (fun value => orbit value (clock-k)) h
    change orbit (orbit x k) (clock-k) = orbit (orbit y k) (clock-k) at h'
    rw [←orbit_add,←orbit_add,show k+(clock-k)=clock by omega,hx,hy] at h'
    contradiction
  · rw [show k=clock+(k-clock) by omega,orbit_add,orbit_add,hx,hy] at h
    exact cycles _ h.symm

private theorem height_zero {w H B : Nat} (hp : m w%2=0)
    (e : m w=1+4^H*B) : H=0 := by
  cases H with
  | zero => rfl
  | succ h =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    omega

private theorem outside_productive {w K : Nat} (hp : m w%2=0)
    (norm : AnchorDecode.norm w 0=m w) (cap : m w-1<9*2^K)
    (table : (List.range (K-36)).all (fun n => AnchorDecode.reject w 0 (36+n)) = true) :
    ¬Productive.Guard w := by
  rintro ⟨r,l,f,k,ps,H,B,t,c,ht,d⟩
  have hh := height_zero hp d.1
  subst H
  have bound : k<K := by
    apply Nat.lt_of_not_ge
    intro hk
    have le := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have hc := (AnchorDecode.decode c ht d).2.2.1
    rw [norm] at hc
    exact (Nat.not_lt_of_ge le) (Nat.lt_of_le_of_lt hc cap)
  have low := (AnchorDecode.limits c).2.2.1
  have row := List.all_eq_true.mp table (k-36) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le low,AnchorDecode.necessary c ht d] at row
  contradiction

private theorem outside_previous {t : Nat}
    (parity : m (Q19Mask.w (Q19Second.u t))%8=2)
    (entry : m (Q19Mask.w (Q19Second.u t))%8388608=6195882)
    (direct : ∀ k, orbit (m (Q19Mask.w (Q19Second.u t))) k ≠
      orbit (3*m (Q19Mask.w (Q19Second.u t))-2) k)
    (prod : ¬Productive.Guard (Q19Mask.w (Q19Second.u t)))
    (point : ¬Q19Point.Guard (Q19Second.u t))
    (zEven : Q19Second.z.at t%2=0) (noPre : ¬Q19Pre.Guard t)
    (noAdded : ¬K16Rest28Q19C1AllLowUnion.Guard t) (noC3 : ¬C3Direct.Extra t)
    (noLast : ¬Q19Last.Last t) (noTrim : ¬LastTrim.Guard t) (noSelect : ¬Q19Select.Guard t) (noEven : ¬K16Rest28Q19C3EvenUnion.Guard t) (noThird : ¬K16Rest28Q19C3Third497Union.Guard t) (noPair : ¬K16Rest28Q19PairHeightUnion.Guard t) (noRestore : ¬K16Rest28Q19AsyncRestoreUnion.Guard t) :
    ¬K16Rest28Q19AsyncRestoreUnion.Candidate (Q19Second.org t) := by
  let w := Q19Mask.w (Q19Second.u t)
  have hp : m w%2=0 := by change m w%8=2 at parity; omega
  have ws (v : Nat) (eq : Q19Second.org t=a+ad*v) : v=w := by
    change a+ad*w=a+ad*v at eq
    exact Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq.symm)
  have params (v : Nat) (eq : Q19Second.org t=Q19Second.org v) : v=t := by
    have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
  rintro ((((((((((((((((((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)|⟨v,prerec,eq⟩)|⟨u,h,s,b,d,eq,_⟩)|⟨v,prev,eq⟩)|⟨v,lastc3,eq⟩)|⟨v,trim,eq⟩)|⟨v,sel,eq⟩)|⟨v,even,eq⟩)|⟨v,third,eq⟩)|⟨v,pair,eq⟩)|⟨v,restored,eq⟩)
  · exact K16Rest28DirectEntryHUnion.outside_change w parity change
  · have hv := ws v eq
    subst v
    have hz := height_zero hp e
    subst H
    have rootEq : 1+3^0*B=m w := by simpa only [Nat.pow_zero,Nat.one_mul] using e.symm
    rw [rootEq] at path
    have rel : QAutomaton.Rel ShadowDirect.start (m w) (3*m w-2) := by
      change ((3*m w-2:Nat):Int)=3*(m w:Int)-2
      have lo : 0<m w := by unfold m; omega
      omega
    exact direct _ (QAutomaton.meet rel path ok)
  · have hv := ws v eq
    subst v
    have hz := height_zero hp e
    subst H
    change m w%8388608=6195882 at entry
    simp only [Nat.pow_zero,Nat.one_mul] at e rem
    omega
  · have hv := ws v eq
    subst v
    exact prod pr
  · have h := ws (Q19Mask.w u) eq
    have eu : u=Q19Second.u t := by dsimp only [w,Q19Mask.w] at h; omega
    exact point (eu ▸ pt)
  · have h := ws (Q19Mask.w (Q19Alt.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u,Q19Alt.u] at h
    omega
  · have h := congrArg (fun i : Nat => i%2048) eq
    have hp' := origin_phase w
    change (a+ad*w)%2048=K16PivotUnion.index v%2048 at h
    dsimp only [K16PivotUnion.index,K16Q64.A,Prog.at] at h
    omega
  · obtain ⟨k,e,_⟩ := (params v eq) ▸ second
    omega
  · obtain ⟨k,e,_⟩ := (params v eq) ▸ evenCut
    omega
  · obtain ⟨k,e,_⟩ := (params v eq) ▸ z1
    omega
  · have old := (params v eq) ▸ prerec
    rcases old with pre|⟨tag,n,d⟩
    · exact noPre pre
    · generalize e : Q19Second.z.at t=value at d
      cases d with
      | step k _ => omega
  · have e := congrArg (fun i : Nat => i%2048) eq
    have hp' := origin_phase w
    change (a+ad*w)%2048=(K16Q64.A.at u)%2048 at e
    dsimp only [K16Q64.A,Prog.at] at e
    omega
  · exact noAdded ((params v eq) ▸ prev)
  · exact ((params v eq) ▸ lastc3).elim noLast noC3
  · exact noTrim (((params v eq) ▸ trim).1)
  · exact noSelect ((params v eq) ▸ sel)
  · exact noEven ((params v eq) ▸ even)
  · exact noThird ((params v eq) ▸ third)
  · exact noPair ((params v eq) ▸ pair)
  · exact noRestore ((params v eq) ▸ restored)


private theorem odd_part {l b : Nat} (h : (3^l*b)%2=1) : b%2=1 := by
  rwa [Nat.mul_mod,EntryHeights.odd3,Nat.one_mul,Nat.mod_mod] at h

private theorem same_height {t h d l b : Nat} (e : Q19Second.z.at t=2^h*d)
    (f : Q19Second.z.at t=2^l*b) (odd : d%2=1) (ob : b%2=1) : l=h ∧ b=d := by
  have eq := f.symm.trans e
  have le := Base0K1L15.uniqueOddPow l h b d ob odd eq
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq⟩

private theorem outside_high {t h d : Nat} (e : Q19Second.z.at t=2^h*d)
    (height : 3≤h) (odd : d%2=1)
    (noEnd : ∀ bs, ¬Q19C1.End (3^h*d) bs) (off3 : (3^h*d)%16≠3) (outside : t%128≠74) :
    ¬Q19Pre.Guard t ∧ ¬K16Rest28Q19C1AllLowUnion.Guard t ∧ ¬C3Direct.Extra t := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨w,_,_,eq,_⟩
    unfold Q19Pre.T at eq
    omega
  · rintro (⟨w,_,_,_,eq,_⟩|⟨⟨l,b,_,f,exit,_⟩,_⟩|⟨l,b,bs,⟨small,f,ob,_⟩,_⟩)
    · unfold Q19Pre.T at eq
      omega
    · have lOdd : (3^l*b)%2=1 := by
        rcases exit with ⟨r,_⟩|⟨_,p⟩
        · omega
        · have r := Q19C1.residue p
          omega
      obtain ⟨hl,hb⟩ := same_height e f odd (odd_part lOdd)
      subst l
      subst b
      rcases exit with ⟨r,_⟩|⟨_,p⟩
      · omega
      · exact noEnd _ p
    · obtain ⟨hl,_⟩ := same_height e f odd ob
      omega
  · rintro ⟨l,b,bs,⟨small,f,ob,_⟩,_,_⟩
    obtain ⟨hl,_⟩ := same_height e f odd ob
    omega

private theorem same_low {w n d l b : Nat} (e : C3EvenCRT.lowPlus.at w=2^n*d)
    (f : C3EvenCRT.lowPlus.at w=2^l*b) (odd : d%2=1) (ob : b%2=1) : l=n ∧ b=d := by
  have eq := f.symm.trans e
  have le := Base0K1L15.uniqueOddPow l n b d ob odd eq
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq⟩

private theorem different_terminal {w n d : Nat} (e : C3EvenCRT.lowPlus.at w=2^n*d)
    (odd : d%2=1) (p79 : (3^n*d)%512≠79)
    (p13451 : (3^n*d)%16384≠13451) : ¬K16Rest28Q19C3EvenUnion.Guard (2*w) := by
  rintro ⟨v,l,b,eq,f,_,r⟩
  have hv : v=w := by omega
  subst v
  have ob : (3^l*b)%2=1 := by omega
  obtain ⟨hl,hb⟩ := same_low e f odd (odd_part ob)
  subst l
  subst b
  omega

private theorem outside_third {w n d : Nat} (e : C3EvenCRT.lowPlus.at w=2^n*d)
    (odd : d%2=1) (phase : (3^n*d)%4096≠3447) (no497 : ¬Q19Source497.Guard (2*w)) :
    ¬K16Rest28Q19C3Third497Union.Guard (2*w) := by
  rintro (⟨v,l,b,eq,_,f,r⟩|source)
  · have hv : v=w := by omega
    subst v
    have ob : (3^l*b)%2=1 := by omega
    obtain ⟨hl,hb⟩ := same_low e f odd (odd_part ob)
    subst l
    subst b
    exact phase r
  · exact no497 source

private theorem outside_pair {t h d : Nat} (e : Q19Second.z.at t=2^h*d)
    (odd : d%2=1) (miss : ¬Q19PairHeight.Hit (3^h*d)) : ¬K16Rest28Q19PairHeightUnion.Guard t := by
  rintro ⟨l,b,_,f,ob,hit⟩
  obtain ⟨hl,hb⟩ := same_height e f odd ob
  subst l
  subst b
  exact miss hit

private theorem no_terminal {c : Nat} (miss : ∀ k, orbit (c-1) k ≠ orbit (27*c-1) k) :
    ∀ bs, ¬Q19C1.End c bs := by
  rintro bs ⟨x,rfl,path,accept⟩
  have rel : QAutomaton.Rel Q19C1.start x (27*x+26) := by
    change ((27*x+26 : Nat) : Int)=27*(x:Int)+26
    omega
  have same := QAutomaton.meet rel path accept
  rw [show 1+x-1=x by omega,show 27*(1+x)-1=27*x+26 by omega] at miss
  exact miss _ same

private theorem delta_at {t K clock : Nat} (g : ¬Q19AsyncDirect.Guard t) (out : Q19Select.Outside t) (osel : ¬Q19Select.Guard t) (oeven : ¬K16Rest28Q19C3EvenUnion.Guard t) (othird : ¬K16Rest28Q19C3Third497Union.Guard t) (opair : ¬K16Rest28Q19PairHeightUnion.Guard t) (orest : ¬K16Rest28Q19AsyncRestoreUnion.Guard t)
    (zEven : Q19Second.z.at t%2=0)
    (hx : orbit (m (Q19Mask.w (Q19Second.u t))) clock=2)
    (hy : orbit (3*m (Q19Mask.w (Q19Second.u t))-2) clock=1)
    (cap : m (Q19Mask.w (Q19Second.u t))-1<9*2^K)
    (table : (List.range (K-36)).all (fun n =>
      AnchorDecode.reject (Q19Mask.w (Q19Second.u t)) 0 (36+n)) = true)
    (point : ¬Q19Point.Guard (Q19Second.u t))
    (noPre : ¬Q19Pre.Guard t) (noActive : ¬K16Rest28Q19C1AllLowUnion.Guard t)
    (noC3 : ¬C3Direct.Extra t) :
    ¬Candidate (Q19Second.org t) := by
  let w := Q19Mask.w (Q19Second.u t)
  have parity : m w%8=2 := by dsimp [w,Q19Mask.w,m]; omega
  have entry : m w%8388608=6195882 := by dsimp [w,Q19Mask.w,m]; omega
  have hp : m w%2=0 := by omega
  have norm : AnchorDecode.norm w 0=m w := by
    have plus : 0<m w := by unfold m; omega
    unfold AnchorDecode.norm
    simp only [Nat.pow_zero,Nat.div_one,Nat.one_mul]
    omega
  rintro (prev|⟨v,hv,eq⟩)
  · exact (
    outside_previous parity entry (no_meeting_reverse hx hy)
      (outside_productive hp norm cap table) point zEven noPre noActive noC3 out.1 out.2 osel oeven othird opair orest) prev
  · have he : v=t := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eq
      omega
    exact g (he ▸ hv)



theorem witness3 :
 LiveNow (org 530511299650) ∧ ¬K16Rest28Q19Third29Union.Candidate (org 530511299650) := by
  refine ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u 530511299650))).1,?_⟩
  have eq : Q19Second.z.at 530511299650=2^3*363028954594768050032773412575855493927134124861 := by decide +kernel
  have lowEq : C3EvenCRT.lowPlus.at 265255649825=2^2*1089086863784304150098320237727566481781402374583 := by decide +kernel
  have noEnd : ∀ bs, ¬Q19C1.End (3^3*363028954594768050032773412575855493927134124861) bs :=
    no_terminal (no_meeting_reverse (clock:=842) (by decide +kernel) (by decide +kernel))
  obtain ⟨pre,prev,c3⟩ := outside_high eq (by decide +kernel) (by decide +kernel)
    noEnd (by decide +kernel) (by decide +kernel)
  have od : ¬Q19AsyncDirect.Guard 530511299650 := by decide +kernel
  have ore : ¬Q19AsyncRestore.Guard 530511299650 := by
    rintro (⟨w,e⟩|⟨w,e⟩|⟨w,e⟩) <;> unfold Q19PairHeight.T at e <;> omega
  have oeven : ¬K16Rest28Q19C3EvenUnion.Guard 530511299650 := different_terminal lowEq (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have othird : ¬K16Rest28Q19C3Third497Union.Guard 530511299650 := outside_third lowEq (by decide +kernel)
    (by decide +kernel) (by rintro ⟨v,e⟩; unfold Q19Source497.T at e; omega)
  have opair := outside_pair eq (by decide +kernel) (by decide +kernel)
  have out : Q19Select.Outside 530511299650 := by
    unfold Q19Select.Outside Q19Last.Last LastTrim.Guard
    constructor
    · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩) <;> omega
    · rintro ⟨v,e⟩; omega
  have old : ¬K16Rest28Q19AsyncDirectUnion.Candidate (org 530511299650) := by
    refine delta_at (K:=158) (clock:=864) od out (by decide +kernel) oeven othird opair ore
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_ pre prev c3
    rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 8488180794413 by
        unfold Q19Aff.Guard Q19Aff.allow
        decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 8488180794413) by decide +kernel) point
  have oldHigh : ¬K16Rest28Q19HighThreeUnion.Candidate (org 530511299650) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact old prev
    · have he : v=530511299650 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩
      omega
  have oldGap : ¬K16Rest28Q19GapSixUnion.Candidate (org 530511299650) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldHigh prev
    · have he : v=530511299650 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixLiveH3.idx at hq; omega
      · unfold NexoQ19GapSixLive.idx at hq; omega
      · unfold NexoQ19GapSixLiveH5.idx at hq; omega
  have oldSmall : ¬K16Rest28Q19GapSixSmallUnion.Candidate (org 530511299650) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldGap prev
    · have he : v=530511299650 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixSmallH3.idx at hq; omega
      · unfold NexoQ19GapSixSmallH4.idx at hq; omega
      · unfold NexoQ19GapSixSmallH5.idx at hq; omega
  have oldNeighbor : ¬K16Rest28Q19GapSixNeighborUnion.Candidate (org 530511299650) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldSmall prev
    · have he : v=530511299650 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixNeighborH3.idx at hq; omega
      · unfold NexoQ19GapSixNeighborH4.idx at hq; omega
      · unfold NexoQ19GapSixNeighborH5.idx at hq; omega
  rintro (prev|⟨v,hv,eqv⟩)
  · exact oldNeighbor prev
  · have he : v=530511299650 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
      omega
    subst v
    rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
    · unfold NexoQ19Third29H3.idx at hq; omega
    · unfold NexoQ19Third29H4.idx at hq; omega
    · unfold NexoQ19Third29H5.idx at hq; omega
#print axioms witness3



theorem witness5 :
 LiveNow (org 11212450598314) ∧ ¬K16Rest28Q19Third29Union.Candidate (org 11212450598314) := by
  refine ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u 11212450598314))).1,?_⟩
  have eq : Q19Second.z.at 11212450598314=2^5*1918170367827656255525889431411833883518808454485 := by decide +kernel
  have lowEq : C3EvenCRT.lowPlus.at 5606225299157=2^4*5754511103482968766577668294235501650556425363455 := by decide +kernel
  have noEnd : ∀ bs, ¬Q19C1.End (3^5*1918170367827656255525889431411833883518808454485) bs :=
    no_terminal (no_meeting_reverse (clock:=968) (by decide +kernel) (by decide +kernel))
  obtain ⟨pre,prev,c3⟩ := outside_high eq (by decide +kernel) (by decide +kernel)
    noEnd (by decide +kernel) (by decide +kernel)
  have od : ¬Q19AsyncDirect.Guard 11212450598314 := by decide +kernel
  have ore : ¬Q19AsyncRestore.Guard 11212450598314 := by
    rintro (⟨w,e⟩|⟨w,e⟩|⟨w,e⟩) <;> unfold Q19PairHeight.T at e <;> omega
  have oeven : ¬K16Rest28Q19C3EvenUnion.Guard 11212450598314 := different_terminal lowEq (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have othird : ¬K16Rest28Q19C3Third497Union.Guard 11212450598314 := outside_third lowEq (by decide +kernel)
    (by decide +kernel) (by rintro ⟨v,e⟩; unfold Q19Source497.T at e; omega)
  have opair := outside_pair eq (by decide +kernel) (by decide +kernel)
  have out : Q19Select.Outside 11212450598314 := by
    unfold Q19Select.Outside Q19Last.Last LastTrim.Guard
    constructor
    · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩) <;> omega
    · rintro ⟨v,e⟩; omega
  have old : ¬K16Rest28Q19AsyncDirectUnion.Candidate (org 11212450598314) := by
    refine delta_at (K:=163) (clock:=878) od out (by decide +kernel) oeven othird opair ore
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_ pre prev c3
    rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 179399209573037 by
        unfold Q19Aff.Guard Q19Aff.allow
        decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 179399209573037) by decide +kernel) point
  have oldHigh : ¬K16Rest28Q19HighThreeUnion.Candidate (org 11212450598314) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact old prev
    · have he : v=11212450598314 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩
      omega
  have oldGap : ¬K16Rest28Q19GapSixUnion.Candidate (org 11212450598314) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldHigh prev
    · have he : v=11212450598314 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixLiveH3.idx at hq; omega
      · unfold NexoQ19GapSixLive.idx at hq; omega
      · unfold NexoQ19GapSixLiveH5.idx at hq; omega
  have oldSmall : ¬K16Rest28Q19GapSixSmallUnion.Candidate (org 11212450598314) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldGap prev
    · have he : v=11212450598314 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixSmallH3.idx at hq; omega
      · unfold NexoQ19GapSixSmallH4.idx at hq; omega
      · unfold NexoQ19GapSixSmallH5.idx at hq; omega
  have oldNeighbor : ¬K16Rest28Q19GapSixNeighborUnion.Candidate (org 11212450598314) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldSmall prev
    · have he : v=11212450598314 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixNeighborH3.idx at hq; omega
      · unfold NexoQ19GapSixNeighborH4.idx at hq; omega
      · unfold NexoQ19GapSixNeighborH5.idx at hq; omega
  rintro (prev|⟨v,hv,eqv⟩)
  · exact oldNeighbor prev
  · have he : v=11212450598314 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
      omega
    subst v
    rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
    · unfold NexoQ19Third29H3.idx at hq; omega
    · unfold NexoQ19Third29H4.idx at hq; omega
    · unfold NexoQ19Third29H5.idx at hq; omega
#print axioms witness5



theorem witness4 :
 LiveNow (org 12242655693370) ∧ ¬K16Rest28Q19Third29Union.Candidate (org 12242655693370) := by
  refine ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u 12242655693370))).1,?_⟩
  have eq : Q19Second.z.at 12242655693370=2^4*4188825479074114202579351988528002800563100570453 := by decide +kernel
  have lowEq : C3EvenCRT.lowPlus.at 6121327846685=2^3*12566476437222342607738055965584008401689301711359 := by decide +kernel
  have noEnd : ∀ bs, ¬Q19C1.End (3^4*4188825479074114202579351988528002800563100570453) bs :=
    no_terminal (no_meeting_reverse (clock:=920) (by decide +kernel) (by decide +kernel))
  obtain ⟨pre,prev,c3⟩ := outside_high eq (by decide +kernel) (by decide +kernel)
    noEnd (by decide +kernel) (by decide +kernel)
  have od : ¬Q19AsyncDirect.Guard 12242655693370 := by decide +kernel
  have ore : ¬Q19AsyncRestore.Guard 12242655693370 := by
    rintro (⟨w,e⟩|⟨w,e⟩|⟨w,e⟩) <;> unfold Q19PairHeight.T at e <;> omega
  have oeven : ¬K16Rest28Q19C3EvenUnion.Guard 12242655693370 := different_terminal lowEq (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have othird : ¬K16Rest28Q19C3Third497Union.Guard 12242655693370 := outside_third lowEq (by decide +kernel)
    (by decide +kernel) (by rintro ⟨v,e⟩; unfold Q19Source497.T at e; omega)
  have opair := outside_pair eq (by decide +kernel) (by decide +kernel)
  have out : Q19Select.Outside 12242655693370 := by
    unfold Q19Select.Outside Q19Last.Last LastTrim.Guard
    constructor
    · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩) <;> omega
    · rintro ⟨v,e⟩; omega
  have old : ¬K16Rest28Q19AsyncDirectUnion.Candidate (org 12242655693370) := by
    refine delta_at (K:=163) (clock:=857) od out (by decide +kernel) oeven othird opair ore
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ?_ pre prev c3
    rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 195882491093933 by
        unfold Q19Aff.Guard Q19Aff.allow
        decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 195882491093933) by decide +kernel) point
  have oldHigh : ¬K16Rest28Q19HighThreeUnion.Candidate (org 12242655693370) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact old prev
    · have he : v=12242655693370 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩
      omega
  have oldGap : ¬K16Rest28Q19GapSixUnion.Candidate (org 12242655693370) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldHigh prev
    · have he : v=12242655693370 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixLiveH3.idx at hq; omega
      · unfold NexoQ19GapSixLive.idx at hq; omega
      · unfold NexoQ19GapSixLiveH5.idx at hq; omega
  have oldSmall : ¬K16Rest28Q19GapSixSmallUnion.Candidate (org 12242655693370) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldGap prev
    · have he : v=12242655693370 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixSmallH3.idx at hq; omega
      · unfold NexoQ19GapSixSmallH4.idx at hq; omega
      · unfold NexoQ19GapSixSmallH5.idx at hq; omega
  have oldNeighbor : ¬K16Rest28Q19GapSixNeighborUnion.Candidate (org 12242655693370) := by
    rintro (prev|⟨v,hv,eqv⟩)
    · exact oldSmall prev
    · have he : v=12242655693370 := by
        unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
        omega
      subst v
      rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
      · unfold NexoQ19GapSixNeighborH3.idx at hq; omega
      · unfold NexoQ19GapSixNeighborH4.idx at hq; omega
      · unfold NexoQ19GapSixNeighborH5.idx at hq; omega
  rintro (prev|⟨v,hv,eqv⟩)
  · exact oldNeighbor prev
  · have he : v=12242655693370 := by
      unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Rest28Shadow34.ad at eqv
      omega
    subst v
    rcases hv with ⟨q,hq⟩|⟨q,hq⟩|⟨q,hq⟩
    · unfold NexoQ19Third29H3.idx at hq; omega
    · unfold NexoQ19Third29H4.idx at hq; omega
    · unfold NexoQ19Third29H5.idx at hq; omega
#print axioms witness4



end NexoThreeRepairFresh

