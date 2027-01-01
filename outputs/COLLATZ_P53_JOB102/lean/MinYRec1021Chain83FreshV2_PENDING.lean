import MinYRec167FreshHP_PENDING
import MinYRec695Chain83_PENDING
import Job24Gap6DirectDelta
namespace MinYRec1021Chain83Fresh
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
open Rest28Shadow34 (a ad m)
open RepairCore RepairBoth
open Q19Decode (Walk)
set_option maxRecDepth 20000
open K16Q64 (A z)
set_option maxHeartbeats 6000000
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


theorem point1021Old : ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org 76222133124123448853019554062796554798163324677022174713002267783318397837301) := by
  refine outside_previous (by decide +kernel) (by decide +kernel)
    (no_meeting (clock:=2003) (by decide +kernel) (by decide +kernel))
    (outside_productive (K:=375) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) ?_ ?_ ?_ ?_
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 1219554129985975181648312865004744876770613194832354795408036284533094365396829 by unfold Q19Aff.Guard Q19Aff.allow;decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 1219554129985975181648312865004744876770613194832354795408036284533094365396829) by decide +kernel) point
  all_goals
    rintro ⟨k,e,_⟩
    dsimp only [Q19Second.z,Prog.at] at e
    omega
theorem point1021Fresh : ¬Independent469Delta.Updated (Q19Second.org 76222133124123448853019554062796554798163324677022174713002267783318397837301) := by
  let t := 76222133124123448853019554062796554798163324677022174713002267783318397837301
  let s := Q19Second.z.at t
  let k := s/128
  let e := 8+9*k
  have shape : s=113+128*k := by decide +kernel
  have ep : e%65536=32768 := by decide +kernel
  have E : e=32768+65536*(e/65536) := by omega
  have W : Walk 1 s e := by rw [shape]; exact .step k (.nil _)
  have old := impossible W (by rw [E]; exact MinYRecUniform167HistoricFresh.wall32768 _)
  have fail := rejects W (by rw [E]; omega)
  have prev := RepairNet.fresh1021 (t:=t) (by decide) fail point1021Old
  have phase : Q19Second.org t%2048=1021 := by decide +kernel
  intro g
  have NP : Q19Second.org t%2048≠1175 := by rw [phase];decide
  have B := (MinYRecCommonLateFresh.beforeLate (Q19Second.org t) NP).mp g
  have C := MinYRecCommonMiddleFresh.beforeMiddle _ (.inr phase) B
  have same (t' : Nat) (eq : Q19Second.org t=Q19Second.org t') : t'=t := by
    dsimp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at eq
    omega
  rcases C with (prior|⟨t',H,G⟩)
  · rcases prior with (pre|⟨t',H,G⟩|⟨u,_,_,_,_,_,_,_,G⟩)
    · exact prev pre
    · have eq := same _ G
      subst t'
      exact old (RepairBoth.reentry H).2.1
    · have U : (A.at u)%2048=167 := by simp only [A,Prog.at]; omega
      rw [G] at phase; omega
  · have eq := same _ G
    subst t'
    obtain ⟨H,j,l,d,n,_,hl,_,hh,hd,_,eq,_⟩:=H
    have H16 : 16≤H := by omega
    have D : 65536∣2^H*d := Nat.dvd_trans (Nat.pow_dvd_pow 2 H16) (Nat.dvd_mul_right _ _)
    change 128*(2^H*d)=9*s+7 at eq
    have E' : e=2^H*d := by unfold e; omega
    rw [←E'] at D
    have Z:=Nat.mod_eq_zero_of_dvd D
    rw [ep] at Z
    contradiction
-- CRT separation of the entire recovered progression from previously integrated Wide145.
theorem disjoint (w v : Nat) :
    Q19Second.org (MinYRec695Chain83Active.t w) ≠ Q19Second.org (MinYRecShadow2Wide145Active.t v) := by
  intro E
  have T : MinYRec695Chain83Active.t w=MinYRecShadow2Wide145Active.t v := by
    dsimp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at E
    omega
  have H := congrArg (fun n : Nat => n%2993155353253689176481146537402947624255349848014848) T
  dsimp only [MinYRec695Chain83Active.t,MinYRecShadow2Wide145Active.t] at H
  omega

theorem witness :
    LiveNow (Q19Second.org (MinYRec695Chain83Active.t 2)) ∧
    ¬Job24Gap6DirectDelta.Updated (Q19Second.org (MinYRec695Chain83Active.t 2)) := by
  let i := Q19Second.org (MinYRec695Chain83Active.t 2)
  have phase : i%2048=1021 := by decide +kernel
  refine ⟨(Rest28Mixed.fresh _).1,?_⟩
  intro h
  rcases h with ((((old|h20)|h21)|h22)|h24)
  · exact point1021Fresh old
  · obtain ⟨⟨t,E⟩,_,_⟩:=h20
    have H := congrArg (fun n : Nat => n%2048) E
    have Q : (K16Q64.A.at (MinYRecUniform167HistoricFresh.u t))%2048=167 := by simp only [K16Q64.A,Prog.at];omega
    change i%2048=(K16Q64.A.at (MinYRecUniform167HistoricFresh.u t))%2048 at H
    rw [phase,Q] at H
    contradiction
  · obtain ⟨⟨t,E⟩,_,_⟩:=h21
    exact disjoint 2 t E
  · obtain ⟨⟨t,off,E⟩,_,_⟩:=h22
    have H := congrArg (fun n : Nat => n%2048) E
    have Q : (K16Q64.A.at (MinYRec167WideFresh.u t))%2048=167 := by simp only [K16Q64.A,Prog.at];omega
    change i%2048=(K16Q64.A.at (MinYRec167WideFresh.u t))%2048 at H
    rw [phase,Q] at H
    contradiction
  · obtain ⟨⟨t,G,E⟩,_,_⟩:=h24
    have H := congrArg (fun n : Nat => n%2048) E
    have Q : (K16Q64.A.at (MinYRec167Gap6Fresh.u t))%2048=167 := by simp only [K16Q64.A,Prog.at];omega
    change i%2048=(K16Q64.A.at (MinYRec167Gap6Fresh.u t))%2048 at H
    rw [phase,Q] at H
    contradiction

theorem paid (w : Nat) (get : Rest28Triple.Get (Q19Second.org (MinYRec695Chain83Active.t w))) :
    Transfer (Q19Second.org (MinYRec695Chain83Active.t w)) :=
  MinYRec695Chain83Active.paid w get
end MinYRec1021Chain83Fresh
#print axioms MinYRec1021Chain83Fresh.disjoint
#print axioms MinYRec1021Chain83Fresh.witness
#print axioms MinYRec1021Chain83Fresh.paid
