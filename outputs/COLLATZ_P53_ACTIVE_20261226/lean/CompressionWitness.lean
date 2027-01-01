import RepairDelta
import CompressionEntry
namespace CompressionWitness
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open Rest28Shadow34 (a ad m)
open RepairCore RepairBoth
set_option maxHeartbeats 8500000
set_option maxRecDepth 65536

-- The exclusion proof follows the previous net audit with new numeric inputs.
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



def T : Nat := 984219091900234471842969067525727868597152618131020551818389449129836594204796393017004282553549057679951293904699816424709477307459350068667803771629760114184496232637988815543951863841741638963517393585447169024951576001901253701225888812310362377497751003027190149865461
def X : Nat := 60262496558595624527875004319930467916895520835963832132027
def W : Nat := 22409638211012596824074945396542028120

theorem point : 0<X ∧ X%2=1 ∧ CompressionEntry.Check 100 X 785=true ∧
    128*(2^116*(X+2^785*W))=9*Q19Second.z.at T+7 := by decide +kernel

theorem excluded : ¬K16Rest28Q19Z1Union.Candidate (Q19Second.org T) := by
  refine outside_previous (by decide +kernel) (by decide +kernel)
    (no_meeting (clock:=5156) (by decide +kernel) (by decide +kernel))
    (outside_productive (K:=1023) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) ?_ ?_ ?_ ?_
  · rintro (affine|point)
    · exact (show ¬Q19Aff.Guard 15747505470403751549487505080411645897554441890096328829094231186077385507276742288272068520856784922879220702475197062795351636919349601098684860346076161826951939722207821048703229821467866223416278297367154704399225216030420059219614220996965798039964016048435042397847389 by unfold Q19Aff.Guard Q19Aff.allow;decide +kernel) affine
    · exact (show ¬Q19Point.GoodPoint (Q19Mask.lastP.at 15747505470403751549487505080411645897554441890096328829094231186077385507276742288272068520856784922879220702475197062795351636919349601098684860346076161826951939722207821048703229821467866223416278297367154704399225216030420059219614220996965798039964016048435042397847389) by decide +kernel) point
  all_goals
    rintro ⟨k,e,_⟩
    have hz : Q19Second.z.at T%128=113 := by decide +kernel
    rw [e] at hz
    omega

theorem fresh : LiveNow (Q19Second.org T) ∧ ¬RepairDelta.Updated (Q19Second.org T) := by
  have eq : T=581621+8388608*117328058707742032032366879883495315146106793657662934281634026662091802859878110053182158774560577592843925226294972470368084586555880316337085219815940870545446423606632806723588927250116066809119867513829132202261874199140221321728931523836894318759173274401091355 := by decide +kernel
  have l : Landing 65536 16 (0+1) (Q19Second.z.at T) := by
    rw [eq]; exact RepairDelta.blocked1021 _
  have fail := negative l
  refine ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u T))).1,?_⟩
  rintro (old|⟨v,g,eqv⟩|⟨u,_,_,_,_,_,_,_,eqv⟩)
  · exact RepairNet.fresh1021 (by decide +kernel) fail.2 excluded old
  · have inj (q r : Nat) (e : Q19Second.org q=Q19Second.org r) : r=q := by
      dsimp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at e
      omega
    have same := inj _ _ eqv
    subst v
    exact fail.1 (reentry g).2.1
  · have h1 : Q19Second.org T%2048=1021 := by decide +kernel
    have h2 : K16Q64.A.at u%2048=167 := by dsimp only [K16Q64.A,Prog.at];omega
    rw [eqv,h2] at h1
    contradiction
end CompressionWitness
