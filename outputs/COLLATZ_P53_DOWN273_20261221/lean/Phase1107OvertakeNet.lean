import Phase85ShadowNet
namespace Phase1107OvertakeNet
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open Phase85Adaptive158 (Row OK sound)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
def rows : List Row := [⟨81558169804787467347,442721857769029238784,67,4214360079335,22876792454961,26,78220530799982766733,"OOEOOEOOOOEOOEEEEEEOOOOOOOEEEEEEOOEEEEEEEEOEEEEOEOEEEOEEOEEEOEEEEEO",24,78220530235123693771,"OEEEEEEOEEOOOEEEEEEEEEEEEEOEOOEEEOOEEEOOEEOEEEOOOEOOEOEOOEEEOEEOOEE",9,81⟩,
⟨17775272467756198970451,113336795588871485128704,75,2615579937350534,16677181699666569,32,20873867521163612154757,"OOEOOEOOOOEOOEEEEEEOOOOOOOOEEEEEEEEOEEOEEEOEEEOOOEEEEEEOEOOOEEOEEEOEOEEEEEO",30,20873867109381347965459,"OEEEEEEOEEOOOEEEEEEEEEEEEEEOOEEOEEOOOOEOOOEOEOEEEOOEEEOOOEOOEOEOOEEEOEEOOEE",9,81⟩,
⟨3419854170408095294473299,116056878683004400771792896,85,39805618871632133,1350851717672992089,36,21257688795427855248000277,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOEOEOEEEEEEOOOEEEOOEOOOEEEEEEEEEOEEEEEOEEEEEOOEEEOEOEEEEEO",34,21257688762073491848667139,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEOOEEOOEOEOEEOOEOOEOOOOEEEEOOOEEEEEOEOOOEOOEOEOOEEEOEEOOEE",9,81⟩,
⟨206323339880896711185974355,232113757366008801543585792,86,1200757082375992961,1350851717672992089,36,42515375979483080345912597,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOEEEOEEEEEEOOOEEEOOEOOOEEEEEEEEEOEEEEEOEEEEEOOEEEOEOEEEEEO",34,42515375946128716946579459,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEOOEEOOEOEOEEOOEOOEOOOOEEEEOOOEEEEEOEOOOEOOEOEOOEEEOEEOOEE",9,81⟩,
⟨52639669369148093884919522575443,243388915243820045087367015432192,106,155265545577616037717564,717897987691852588770249,48,45104422627503987502316311281605,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOEOEOEOEEEEOEEOEEOEEOEOOEOOOOOEEEEEEOEEEEEEOOEOOOEEEEEEOEEEOOEEEEEOEOEOEEEEEO",46,45104422609778111263011309089747,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEOOEOOOEEOOOEEOEOOOEOEOOOEOEEEEEOOEEOOOOEOOOEOEOEEEOOEEEOOOEOOEOEOOEEEOEEOOEE",9,81⟩,
⟨238034680609842801805198100055123,486777830487640090174734030864384,107,351052590130268819128868,717897987691852588770249,48,90208844398658493065039728607173,"OOEOOEOOOOEOOEEEEEEOOOOOOOOOOOOEEEOEOEEEEOEEOEEOEEOEOOEOOOOOEEEEEEOEEEEEEOOEOOOEEEEEEOEEEOOEEEEEOEOEOEEEEEO",46,90208844380932616825734726415315,"OEEEEEEOEEOOOEEEEEEEEEEEEEEEEEEOOEOOOEEOOOEEOEOOOEOEOOOEOEEEEEOOEEOOOOEOOOEOEOEEEOOEEEOOOEOOEOEOOEEEOEEOOEE",9,81⟩]
theorem checked : rows.all (fun r => decide (OK r))=true := by decide +kernel
theorem directRow (r : Row) (t : Nat) (h : r∈rows) : Transfer (r.a+r.d*t) :=
  sound r t (of_decide_eq_true (List.all_eq_true.mp checked r h))

def val (r : Row) (t : Nat) := r.a+r.d*t
def Cut (j : Nat) : Prop :=
  ∃ r : Row, r∈rows ∧ ∃ t : Nat, j=val r t ∧ j%54≠9
private theorem facts : rows.all (fun r =>
    decide (r.a%49152=1107 ∧ r.d%49152=0 ∧ r.d*9%54=0) &&
    (List.range 9).all (fun t => if val r t %54≠9 then decide (P53Flex.AffineFlex (val r t) (r.d*9)) else true)) = true := by
  decide +kernel
theorem cut_active {j : Nat} (h : Cut j) : Phase1107GuardedCandidate.Active j := by
  obtain ⟨r,hr,t,rfl,hg⟩ := h
  have hc := List.all_eq_true.mp facts r hr
  simp only [Bool.and_eq_true] at hc
  have hd := hc
  obtain ⟨hb,hs,hm⟩ := (of_decide_eq_true hd.1 :
    r.a%49152=1107 ∧ r.d%49152=0 ∧ r.d*9%54=0)
  have he : val r t = val r (t%9)+(r.d*9)*(t/9) := by
    calc
      val r t = val r (t%9+9*(t/9)) := congrArg (val r) (Nat.mod_add_div t 9).symm
      _ = _ := by simp only [val, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hres : val r (t%9)%54 ≠ 9 := by
    rw [he,Nat.add_mod,Nat.mul_mod,hm,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at hg
    exact hg
  have flag := List.all_eq_true.mp hd.2 (t%9) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [if_pos hres] at flag
  have flex : P53Flex.FlexSafe (val r t) := by
    rw [he]
    exact P53Flex.affineFlex _ _ _ (of_decide_eq_true flag)
  have hrm : val r t %49152=1107 := by
    unfold val
    rw [Nat.add_mod,Nat.mul_mod,hb,hs]
    simp
  have eq : val r t = Phase1107AdaptiveNet.a (val r t/49152) := by unfold Phase1107AdaptiveNet.a; omega
  rw [eq] at flex ⊢
  exact Phase1107AdaptiveNet.active _ flex

theorem direct {j : Nat} (h : Cut j) : Transfer j := by
  obtain ⟨r,hr,t,rfl,_⟩ := h
  exact directRow r t hr

def Exterior : Prop :=
  ∀ j, Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 →
    ¬Phase829.Removed j → j%2048≠73 → ¬Phase1107GuardedCandidate.Cut j →
    ¬Joint73_1107_85.Cut85 j → ¬Phase1107AdaptiveNet.Cut j → ¬Phase85ShadowNet.Cut j → ¬Cut j → Transfer j
theorem remaining_iff : CollatzResidualBase0Rank0P53Phase829.Remaining0 ↔ Exterior := by
  constructor
  · intro h j hj ha h51 h1569 hr _ _ _ _ _ _
    exact h j hj ha h51 h1569 hr
  · intro h
    apply Phase85ShadowNet.remaining_iff.mpr
    intro j hj ha h51 h1569 hr h73 h1107 h85 hadapt hshadow
    by_cases hnew : Cut j
    · exact direct hnew
    · exact h j hj ha h51 h1569 hr h73 h1107 h85 hadapt hshadow hnew
theorem collatz_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Exterior :=
  CollatzResidualBase0Rank0P53Phase829.convergence_iff_remaining.trans remaining_iff
theorem count : (rows.map (fun r =>
    ((List.range 9).filter (fun t => decide (val r t % 54 ≠ 9))).length)).sum = 48 := by
  decide +kernel
#print axioms cut_active
#print axioms remaining_iff
#print axioms count
end Phase1107OvertakeNet
