import Job87EarlyAnchor75Delta1021
namespace NexoJob87Old114287
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
open Rest28Shadow34 (a ad m)
open RepairCore RepairBoth
open K16Q64 (A z)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
private theorem origin_phase (w : Nat) : (a+ad*w)%2048=1021 := by unfold a ad; omega
private theorem cycles : ∀ k : Nat, orbit 1 k ≠ orbit 2 k := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1=1+k by omega,orbit_add,orbit_add,
      show orbit 1 1=2 by decide,show orbit 2 1=1 by decide]
    exact Ne.symm ih

private theorem no_meeting {x clock : Nat}
    (hx : orbit x clock=1) (hy : orbit (3*x-2) clock=2) (k : Nat) :
    orbit x k ≠ orbit (3*x-2) k := by
  intro h
  by_cases hk : k≤clock
  · have h' := congrArg (fun y => orbit y (clock-k)) h
    change orbit (orbit x k) (clock-k) = orbit (orbit (3*x-2) k) (clock-k) at h'
    rw [←orbit_add,←orbit_add,show k+(clock-k)=clock by omega,hx,hy] at h'
    contradiction
  · rw [show k=clock+(k-clock) by omega,orbit_add,orbit_add,hx,hy] at h
    exact cycles _ h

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
    (no2 : ¬Q19Second.Guard t) (noE : ¬Q19Even.Guard t) (noZ : ¬Q19Z1.Guard t) :
    ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org t) := by
  let w := Q19Mask.w (Q19Second.u t)
  have hp : m w%2=0 := by change m w%8=2 at parity; omega
  have ws (v : Nat) (eq : Q19Second.org t=a+ad*v) : v=w := by
    change a+ad*w=a+ad*v at eq
    exact Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq.symm)
  have params (v : Nat) (eq : Q19Second.org t=Q19Second.org v) : v=t := by
    have h := ws (Q19Mask.w (Q19Second.u v)) eq
    dsimp only [w,Q19Mask.w,Q19Second.u] at h
    omega
  rintro ((((((((change|⟨v,⟨⟨H,B,e,bs,ok,path⟩,_⟩,eq⟩|⟨v,⟨H,B,e,rem⟩,eq⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)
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
  · exact no2 ((params v eq) ▸ second)
  · exact noE ((params v eq) ▸ evenCut)
  · exact noZ ((params v eq) ▸ z1)


theorem test114287 : ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org 114287) := by
  refine outside_previous (by decide +kernel) (by decide +kernel)
    (no_meeting (clock:=732) (by decide +kernel) (by decide +kernel))
    (outside_productive (K:=133) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) ?_ ?_ ?_ ?_
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 1828605 by unfold Q19Aff.Guard Q19Aff.allow;decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 1828605) by decide +kernel) point
  · rintro ⟨k,e,g⟩
    dsimp only [Q19Second.z,Prog.at] at e
    rcases g with ⟨q,hq,_⟩|⟨a,ha,_⟩ <;> omega
  all_goals
    rintro ⟨k,e,_⟩
    dsimp only [Q19Second.z,Prog.at] at e
    omega

theorem noDerives (s : Nat) (hs : s%128=127) : ¬∃ tag n, Q19Rec.Derives tag n s := by
  rintro ⟨tag,n,d⟩
  cases d with
  | base h =>
    cases h with
    | seven k g => rcases g with ⟨q,hq,_⟩|⟨a,ha,_⟩ <;> omega
    | three k g => omega
    | fortyNine k g => omega
  | step k h => omega
theorem offRepair : ¬RepairDelta.Updated (Q19Second.org 114287) := by
  have fail : ¬∃ tag n, Q19Rec.Derives tag n (Q19Second.z.at 114287) := noDerives _ (by decide)
  rintro (old|⟨v,g,eq⟩|⟨u,_,_,_,_,_,_,_,eq⟩)
  · exact RepairNet.fresh1021 (by decide) fail test114287 old
  · have same : v=114287 := by
      dsimp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad] at eq
      omega
    subst v
    have H := (RepairBoth.reentry g).1
    exact (by decide : Q19Second.z.at 114287%128≠113) H
  · have H := congrArg (fun x : Nat => x%2048) eq
    have p : Q19Second.org 114287%2048=1021 := by decide
    have q : K16Q64.A.at u%2048=167 := by simp only [A,Prog.at];omega
    change Q19Second.org 114287%2048=A.at u%2048 at H
    rw [p,q] at H
    contradiction
#print axioms test114287
#print axioms offRepair
end NexoJob87Old114287

namespace NexoJob87Fresh114287
open TerrasClock (orbit orbit_add)
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000
def t : Nat := 114287
def i : Nat := Q19Second.org t
theorem phase : i%2048=1021 := by decide +kernel
theorem same (s : Nat) (E : i=Q19Second.org s) : t=s := by
  dsimp only [i,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad] at E
  omega
theorem off167 (u : Nat) (E : i=K16Q64.A.at u) : False := by
  have P := phase
  rw [E] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem offCompression : ¬CompressionDelta.Updated i := by
  rintro (old|⟨s,G,E⟩)
  · exact NexoJob87Old114287.offRepair old
  · have S := same s E
    subst s
    obtain ⟨H,k,l,d,n,_,hl,_,hH,_,_,eq,_⟩ := G
    change 128*(2^H*d)=9*625657325257456927909164966059586283953919+7 at eq
    omega
theorem offIndependent : ¬Independent469Delta.Updated i := by
  intro h
  have NP : i%2048≠1175 := by rw [phase]; decide
  exact offCompression (MinYRecCommonMiddleFresh.beforeMiddle i (.inr phase) ((MinYRecCommonLateFresh.beforeLate i NP).mp h))
theorem witness : LiveNow i ∧ ¬Job37CrossCycleChain229Delta.Updated i := by
  refine ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u 114287))).1,?_⟩
  intro h
  rcases h with (((((((((((((((old|h20)|h21)|h22)|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31)|h32)|h33)|h36)|h37)
  · exact offIndependent old
  · obtain ⟨⟨u,E⟩,_,_⟩:=h20
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h21
    have H := same _ E
    unfold t MinYRecShadow2Wide145Active.t at H
    omega
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h22
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h24
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h25
    have H := same _ E
    unfold t MinYRec695Chain83Active.t at H
    omega
  · obtain ⟨⟨u,E⟩,_,_⟩:=h26
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h27
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h28
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h29
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h30
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h31
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h32
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h33
    exact off167 _ E
  · obtain ⟨⟨g,u,E⟩,_,_⟩:=h36
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h37
    exact off167 _ E
theorem after38 : LiveNow i ∧ ¬Job38Positive2Delta.Updated i := by
  refine ⟨witness.1,?_⟩
  rintro (old|hit)
  · exact witness.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · have h := same _ E
      change 114287=17358837+2^792*v at h
      omega
theorem after39 : LiveNow i ∧ ¬Job39HighShadowDelta.Updated i := by
  refine ⟨after38.1,?_⟩
  rintro (old|hit)
  · exact after38.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · have h := same _ E
      change 114287=236943727+1073741824*v at h
      omega
theorem after40 : LiveNow i ∧ ¬Job40HighShadow13Delta.Updated i := by
  refine ⟨after39.1,?_⟩
  rintro (old|hit)
  · exact after39.2 old
  · obtain ⟨v,_,E⟩ := hit.1
    exact off167 _ E
theorem after51 : LiveNow i ∧ ¬Job51AllDelta.Updated i := by
  refine ⟨after40.1,?_⟩
  intro h
  rcases h with (((((((((((old|h41)|h42)|h43)|h44)|h45)|h46)|h47)|h48)|h49)|h50)|h51)
  · exact after40.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := h41
    have H := same _ E
    change 114287=367+512*w at H
    omega
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h42
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h43
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h44
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h45
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h46
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h47
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h48
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h49
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h50
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h51
    exact off167 _ E
theorem after53 : LiveNow i ∧ ¬Job53T45Delta1021.Updated i := by
  refine ⟨after51.1,?_⟩
  rintro (old|hit)
  · exact after51.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := hit
    have H := same _ E
    change 114287=45+512*w at H
    omega
theorem after54 : LiveNow i ∧ ¬Job54Offset17Delta1021.Updated i := by
  refine ⟨after53.1,?_⟩
  rintro (old|hit)
  · exact after53.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Offset17Bank1021.t r w) from E)
    rcases rr with rfl|rfl|rfl
    all_goals
      dsimp [t,Offset17Bank1021.t,Offset17Bank1021.row37,Offset17Bank1021.row133,Offset17Bank1021.row197] at H
      omega
theorem after55 : LiveNow i ∧ ¬Job55Gap54Delta1021.Updated i := by
  refine ⟨after54.1,?_⟩
  rintro (old|hit)
  · exact after54.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (Gap54Pay1021.t w) from E)
    dsimp [t,Gap54Pay1021.t,Gap54Normalize1021.t] at H
    omega
theorem after56 : LiveNow i ∧ ¬Job56Gap47Delta1021.Updated i := by
  refine ⟨after55.1,?_⟩
  rintro (old|hit)
  · exact after55.2 old
  · obtain ⟨⟨e,he,c,hc,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Gap47Bank1021.t (Gap47Table1021.row e c) w) from E)
    simp only [Gap47Table1021.bank,List.mem_cons,List.mem_nil_iff,false_or,or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    all_goals
      dsimp [t,Gap47Bank1021.t,Gap47Bank1021.s,Gap54Normalize1021.t,Gap47Table1021.row,Gap47Refine1021.split,Gap47Table1021.E53,Gap47Table1021.E43,Gap47Table1021.E109,Gap47Table1021.E91,Gap47Bank1021.row53,Gap47Bank1021.row43,Gap47Bank1021.row109,Gap47Bank1021.row91] at H
      omega
theorem after57 : LiveNow i ∧ ¬Job57Gap14Delta1021.Updated i := by
  refine ⟨after56.1,?_⟩
  rintro (old|hit)
  · exact after56.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Gap14Bank1021.t r w) from E)
    rcases rr with rfl|rfl|rfl|rfl
    all_goals
      dsimp [t,Gap14Bank1021.t,Gap14Bank1021.s,Gap54Normalize1021.t,Gap14Bank1021.row89,Gap14Bank1021.row153,Gap14Bank1021.row261,Gap14Bank1021.row299] at H
      omega
theorem after58 : LiveNow i ∧ ¬Job58Gap8Delta1021.Updated i := by
  refine ⟨after57.1,?_⟩
  rintro (old|hit)
  · exact after57.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Gap8Bank1021.t r w) from E)
    rcases rr with rfl|rfl
    all_goals
      dsimp [t,Gap8Bank1021.t,Gap8Bank1021.s,Gap54Normalize1021.t,Gap8Bank1021.row417,Gap8Bank1021.row299] at H
      omega
theorem after59 : LiveNow i ∧ ¬Job59Run2Delta1021.Updated i := by
  refine ⟨after58.1,?_⟩
  rintro (old|hit)
  · exact after58.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    have H := same _ (show i=Q19Second.org (Run2Bank1021.t r w) from E)
    rcases rr with rfl|rfl
    all_goals
      dsimp [t,Run2Bank1021.t,Run2Bank1021.s,Gap54Normalize1021.t,Run2Bank1021.row257,Run2Bank1021.row345] at H
      omega
theorem after60 : LiveNow i ∧ ¬Job60ExtraEvenDelta1021.Updated i := by
  refine ⟨after59.1,?_⟩
  rintro (old|hit)
  · exact after59.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    subst r
    have H := same _ (show i=Q19Second.org (ExtraEvenBank1021.t ExtraEvenBank1021.row9501 w) from E)
    dsimp [t,ExtraEvenBank1021.t,ExtraEvenBank1021.s,Gap54Normalize1021.t,ExtraEvenBank1021.row9501] at H
    omega
#print axioms after60

theorem after61 : LiveNow i ∧ ¬Job61RedV41Delta1021.Updated i := by
  refine ⟨after60.1,?_⟩
  rintro (old|hit)
  · exact after60.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV41Bank1021.t r w) from E)
    rcases rr with rfl|rfl <;> (dsimp [t,RedV41Bank1021.t] at H;omega)
theorem after62 : LiveNow i ∧ ¬Job62ThreeEvenDelta1021.Updated i := by
  refine ⟨after61.1,?_⟩
  rintro (old|hit)
  · exact after61.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (ThreeEvenAdaptive1021.t w) from E)
    dsimp [t,ThreeEvenAdaptive1021.t,ThreeEvenAdaptive1021.s,Gap54Normalize1021.t] at H
    omega
theorem after63 : LiveNow i ∧ ¬Job63ThreeEvenOddDelta1021.Updated i := by
  refine ⟨after62.1,?_⟩
  rintro (old|hit)
  · exact after62.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (ThreeEvenAdaptive1021.t w) from E)
    dsimp [t,ThreeEvenAdaptive1021.t,ThreeEvenAdaptive1021.s,Gap54Normalize1021.t] at H
    omega
#print axioms after63

theorem after64 : LiveNow i ∧ ¬Job64RedV43Delta1021.Updated i := by
  refine ⟨after63.1,?_⟩
  rintro (old|hit)
  · exact after63.2 old
  · obtain ⟨⟨row,mem,w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV41Bank1021.t row.a w) from E)
    have all : RedV43Bank1021.rows.all (fun r => decide (r.a%256≠223))=true := by decide +kernel
    have neq := of_decide_eq_true (List.all_eq_true.mp all row mem)
    dsimp [t,RedV41Bank1021.t] at H
    exact neq (by omega)
theorem after65 : LiveNow i ∧ ¬Job65H9RationalDelta.Updated i := by
  refine ⟨after64.1,?_⟩
  rintro (old|hit)
  · exact after64.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (H9Rational1985.t w) from E)
    dsimp [t,H9Rational1985.t,H9Rational1985.s,Gap54Normalize1021.t] at H
    omega
#print axioms after65
theorem after66 : LiveNow i ∧ ¬Job66RedV44Delta1021.Updated i := by
  refine ⟨after65.1,?_⟩
  rintro (old|hit)
  · exact after65.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV44Adaptive.t w) from E)
    dsimp [t,RedV44Adaptive.t,RedV44Adaptive.s] at H
    omega
theorem after67 : LiveNow i ∧ ¬Job67RationalHeightDelta.Updated i := by
  refine ⟨after66.1,?_⟩
  rintro (old|hit)
  · exact after66.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RationalHeightBank.t r w) from E)
    dsimp [t,RationalHeightBank.t,Gap54Normalize1021.t] at H
    omega
theorem after68 : LiveNow i ∧ ¬Job68RedV45Delta1021.Updated i := by
  refine ⟨after67.1,?_⟩
  rintro (old|hit)
  · exact after67.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV45Adaptive.t w) from E)
    dsimp [t,RedV45Adaptive.t,RedV45Adaptive.s] at H
    omega
#print axioms after68
theorem after69 : LiveNow i ∧ ¬Job69RedRecutDelta1021.Updated i := by
  refine ⟨after68.1,?_⟩
  rintro (old|hit)
  · exact after68.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H:=same _ (show i=Q19Second.org (RedV45Recut.t w) from E)
    dsimp [t,RedV45Recut.t,RedV45Recut.s] at H
    omega
theorem after70 : LiveNow i ∧ ¬Job70RedV47Delta1021.Updated i := by
  refine ⟨after69.1,?_⟩
  rintro (old|hit)
  · exact after69.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H:=same _ (show i=Q19Second.org (RedV47Recut.t w) from E)
    dsimp [t,RedV47Recut.t,RedV47Recut.s] at H
    omega
theorem after71 : LiveNow i ∧ ¬Job71RedV47JointDelta1021.Updated i := by
  refine ⟨after70.1,?_⟩
  rintro (old|hit)
  · exact after70.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    have H:=same _ (show i=Q19Second.org (RedV45Adaptive.t w) from E)
    dsimp [t,RedV45Adaptive.t,RedV45Adaptive.s] at H
    omega
theorem after72 : LiveNow i ∧ ¬Job72RedV48Delta1021.Updated i := by
  refine ⟨after71.1,?_⟩
  rintro (old|hit)
  · exact after71.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV48TwoSource.t w) from E)
    dsimp [t,RedV48TwoSource.t,RedV48TwoSource.s] at H
    omega
theorem after73 : LiveNow i ∧ ¬Job73RedV49Delta1021.Updated i := by
  refine ⟨after72.1,?_⟩
  rintro (old|hit)
  · exact after72.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV49OddLift.t w) from E)
    dsimp [t,RedV49OddLift.t,RedV49OddLift.s] at H
    omega
theorem after74 : LiveNow i ∧ ¬Job74RedV50Delta1021.Updated i := by
  refine ⟨after73.1,?_⟩
  rintro (old|hit)
  · exact after73.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV50UniformLift.t w) from E)
    dsimp [t,RedV50UniformLift.t,RedV50UniformLift.s] at H
    omega
theorem after75 : LiveNow i ∧ ¬Job75RedV51Delta1021.Updated i := by
  refine ⟨after74.1,?_⟩
  rintro (old|hit)
  · exact after74.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV51RedNSource.t w) from E)
    dsimp [t,RedV51RedNSource.t,RedV51RedNSource.s] at H
    omega
theorem after76 : LiveNow i ∧ ¬Job76RedV52Delta1021.Updated i := by
  refine ⟨after75.1,?_⟩
  rintro (old|hit)
  · exact after75.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV52TwoPaid.t w) from E)
    dsimp [t,RedV52TwoPaid.t,RedV52TwoPaid.s] at H
    omega
theorem after77 : LiveNow i ∧ ¬Job77V73DirectDelta1021.Updated i := by
  refine ⟨after76.1,?_⟩
  rintro (old|hit)
  · exact after76.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV73DirectBank.tRef w) from E)
    dsimp [t,RedV73DirectBank.tRef] at H
    omega
theorem after78 : LiveNow i ∧ ¬Job78V75DirectDelta1021.Updated i := by
  refine ⟨after77.1,?_⟩
  rintro (old|hit)
  · exact after77.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV75Direct.tRef w) from E)
    dsimp [t,RedV75Direct.tRef] at H
    omega
theorem after79 : LiveNow i ∧ ¬Job79V76WideDelta1021.Updated i := by
  refine ⟨after78.1,?_⟩
  rintro (old|hit)
  · exact after78.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV76WideBank.tRef w) from E)
    dsimp [t,RedV76WideBank.tRef] at H
    omega
theorem after80 : LiveNow i ∧ ¬Job80V77UnionDelta1021.Updated i := by
  refine ⟨after79.1,?_⟩
  rintro (old|hit)
  · exact after79.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (Job80V77UnionDelta1021.tRef w) from E)
    dsimp [t,Job80V77UnionDelta1021.tRef] at H
    omega
theorem after81 : LiveNow i ∧ ¬Job81V78GapTwoDelta1021.Updated i := by
  refine ⟨after80.1,?_⟩
  rintro (old|hit)
  · exact after80.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV78GapTwoBank.tRef w) from E)
    dsimp [t,RedV78GapTwoBank.tRef] at H
    rcases G with g|g|g <;> omega
theorem after82 : LiveNow i ∧ ¬Job82V79HeightDelta1021.Updated i := by
  refine ⟨after81.1,?_⟩
  rintro (old|hit)
  · exact after81.2 old
  · obtain ⟨⟨w,⟨h,u,hp,hu,G,_⟩,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV78GapTwoBank.tRef w) from E)
    dsimp [t,RedV78GapTwoBank.tRef] at H
    have W : w=13 := by omega
    subst w
    have mod16 : RedV78GapTwoBank.Rref.at 13%16=13 := by decide +kernel
    cases h with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ,show (16^k*16)*u=16*(16^k*u) by ac_rfl] at G
      have pos : 0<16^k*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
      omega
theorem after83 : LiveNow i ∧ ¬Job83V80MinusDelta1021.Updated i := by
  refine ⟨after82.1,?_⟩
  rintro (old|hit)
  · exact after82.2 old
  · obtain ⟨⟨w,⟨G,_⟩,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV78GapTwoBank.tRef w) from E)
    dsimp [t,RedV78GapTwoBank.tRef] at H
    omega
theorem after84 : LiveNow i ∧ ¬Job84V81ReverseDelta1021.Updated i := by
  refine ⟨after83.1,?_⟩
  rintro (old|hit)
  · exact after83.2 old
  · obtain ⟨⟨w,⟨G,_,_⟩,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV78GapTwoBank.tRef w) from E)
    dsimp [t,RedV78GapTwoBank.tRef] at H
    omega
theorem after85 : LiveNow i ∧ ¬Job85V82SevenDelta1021.Updated i := by
  refine ⟨after84.1,?_⟩
  rintro (old|hit)
  · exact after84.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV78GapTwoBank.tRef w) from E)
    dsimp [t,RedV78GapTwoBank.tRef,RedV82DirectSeven.GoodSeven] at H G
    omega
#print axioms after85
theorem after86 : LiveNow i ∧ ¬Job86V83FiveDelta1021.Updated i := by
  refine ⟨after85.1,?_⟩
  rintro (old|hit)
  · exact after85.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    have H := same _ (show i=Q19Second.org (RedV78GapTwoBank.tRef w) from E)
    dsimp [t,RedV78GapTwoBank.tRef] at H
    have W : w=13 := by omega
    subst w
    have neq : (13:Nat)%16≠5 := by decide
    exact neq G.1
#print axioms after86
theorem after87 : LiveNow i ∧ ¬Job87EarlyAnchor75Delta1021.Updated i := by
  refine ⟨after86.1,?_⟩
  rintro (old|hit)
  · exact after86.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob86EarlyAnchor75.O.at v at E
    rw [NexoJob86EarlyAnchor75.origin] at E
    have H := same _ E
    dsimp [t] at H
    omega
#print axioms after87
end NexoJob87Fresh114287

