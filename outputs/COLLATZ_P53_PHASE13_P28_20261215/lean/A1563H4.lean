import A1563Cut47

/-! A short pair of odd sources selected before the h=4 split.
All six paths include their actual starting point. The external premise
deliberately excludes every index of row 1563. -/
namespace A1563H4

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563Clock (Reserve Hit Live First first_meeting)
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A111431 (Outside)

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def a (t : Nat) := 22379183257115+35184372088832*t
def u (t : Nat) := 14161826904891+22265110462464*t
def v (t : Nat) := 212907399385+334731302496*t
def left (t : Nat) := 3360667908095+5283615080448*t
def middle (t : Nat) := 638722198157+1004193907488*t
def right (t : Nat) := 4850296692257+7625597484987*t

theorem price (t : Nat) :
    a t=22379183257115+2^45*t ∧ 0 < v t ∧ v t < u t ∧ u t < a t ∧
    2 < left t ∧ 2 < middle t ∧ 2 < right t ∧ right t < a t := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [a,u,v,left,middle,right] <;> omega

theorem ax (t : Nat) :
    Path (X (a t)) 17 (left t) 8 20173 "OOEEOOOOEEOEOEEEE" := by
  have p : Path 67137549771347 17 3360667908095 8 20173 "OOEEOOOOEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (a t)=67137549771347+105553116266496*t by unfold X a; omega]
  exact liftAffine (z:=805306368) p (by decide) (by decide) t

theorem ux (t : Nat) :
    Path (X (u t)) 10 (left t) 4 605 "OOEEOEEEEO" := by
  have p : Path 42485480714675 10 3360667908095 4 605 "OOEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (u t)=42485480714675+66795331387392*t by unfold X u; omega]
  exact liftAffine (z:=65229815808) p (by decide) (by decide) t

theorem uy (t : Nat) :
    Path (Y (u t)) 33 (middle t) 15 578257105 "OEEOEEOOOEOOOEEEOOOOEEOOEEEEOEEEE" := by
  have p : Path 382369326432077 33 638722198157 15 578257105 "OEEOEEOOOEOOOEEEOOOOEEOOEEEEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u t)=382369326432077+601157982486528*t by unfold Y u; omega]
  exact liftAffine (z:=69984) p (by decide) (by decide) t

theorem vx (t : Nat) :
    Path (X (v t)) 0 (middle t) 0 0 "" := by
  have p : Path 638722198157 0 638722198157 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show X (v t)=638722198157+1004193907488*t by unfold X v; omega]
  exact liftAffine (z:=1004193907488) p (by decide) (by decide) t

theorem vy (t : Nat) :
    Path (Y (v t)) 5 (right t) 3 19 "OOOEE" := by
  have p : Path 5748499783415 5 4850296692257 3 19 "OOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (v t)=5748499783415+9037745167392*t by unfold Y v; omega]
  exact liftAffine (z:=282429536481) p (by decide) (by decide) t

theorem ay (t : Nat) :
    Path (Y (a t)) 45 (right t) 24 76391806411699 "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEO" := by
  have p : Path 604237947942125 45 4850296692257 24 76391806411699 "OEEOEOOEEEEEEEOOOOOOOOOOOOOOEOOEEOEOOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a t)=604237947942125+949978046398464*t by unfold Y a; omega]
  exact liftAffine (z:=27) p (by decide) (by decide) t

/-- Three directed uses of physical coalescence. The middle meeting
is literally Y(u) after 33 steps at the initial X(v). -/
theorem meetings (t : Nat) :
    orbit (X (a t)) 17 = orbit (X (u t)) 10 ∧
    orbit (Y (u t)) 33 = X (v t) ∧
    orbit (Y (v t)) 5 = orbit (Y (a t)) 45 :=
  ⟨(ax t).1.trans (ux t).1.symm,(uy t).1.trans (vx t).1.symm,
    (vy t).1.trans (ay t).1.symm⟩

theorem clocks (t : Nat) :
    (∀ n, First (X (a t)) n → ∃ k, First (X (u t)) k ∧ n=k+7) ∧
    (∀ n, First (Y (u t)) n → ∃ k, First (X (v t)) k ∧ n=k+33) ∧
    (∀ n, First (Y (v t)) n → ∃ k, First (Y (a t)) k ∧ k=n+40) := by
  obtain ⟨l,m,r⟩ := meetings t
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn l (by rw [(ax t).1]; unfold left; omega)
    exact ⟨k,hk,by omega⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting (u:=X (v t)) (l:=0) hn m
      (by rw [(uy t).1]; unfold middle; omega)
    exact ⟨k,hk,by omega⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn r (by rw [(vy t).1]; unfold right; omega)
    exact ⟨k,hk,by omega⟩

def Mask (i : Nat) : Prop :=
  (i%8192=6971 ∧ i%54=15) ∨ (i%32=25 ∧ i%54=13)

theorem masks (t : Nat) : Mask (u t) ∧ Mask (v t) := by
  refine ⟨Or.inl ?_,Or.inr ?_⟩ <;> simp only [u,v] <;> omega

theorem eligible (i : Nat) (m : Mask i) : Eligible0 i ∧ i%2048≠1563 := by
  unfold Mask at m
  refine ⟨⟨?_,?_,?_⟩,by omega⟩
  · rintro ⟨s,e⟩; omega
  · rintro ⟨s,e⟩; omega
  · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,guard,_⟩)
    · omega
    · rw [Nat.mul_assoc] at guard
      omega

/-- Use only the exterior that excludes all of row 1563. -/
theorem pointwise (E : Reserve) (i : Nat) (m : Mask i) : Transfer i := by
  have el := (eligible i m).1
  unfold Mask at m
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have no58 : ¬ Base0Corte58Q12.Removed58 i := by
    intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  have prior := A7971387.priorNo54 i (by omega) el (by omega) direct
    (by omega) (by omega) (by omega) no58
  apply E i prior fav (by omega) (by omega) (by omega)
  · intro h
    have := A1563R38.support h
    omega
  · rintro ((hit | h797) | h1563)
    · rcases hit with h | rows
      · have := CollatzResidualBase0Rank0A111431.support h
        omega
      · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
          A11OrderedRestoration.Row1387 at rows
        omega
    · unfold Phase797 at h797
      omega
    · omega

theorem transport (t : Nat) (hu : Transfer (u t)) (hv : Transfer (v t)) :
    Transfer (a t) := by
  obtain ⟨l,m,r⟩ := meetings t
  intro hx
  have h := (converges_shift _ 17).mpr hx
  rw [l] at h
  have y := hu ((converges_shift _ 10).mp h)
  have x := (converges_shift _ 33).mpr y
  rw [m] at x
  have last := (converges_shift _ 5).mpr (hv x)
  rw [r] at last
  exact (converges_shift _ 45).mp last

theorem transferFamily (E : Reserve) (t : Nat) : Transfer (a t) :=
  transport t (pointwise E _ (masks t).1) (pointwise E _ (masks t).2)

/-- The entire return66 producer fits, even when its historical terminal
z fails the mask. No clean-odd assumption, deadline or return count. -/
theorem includes66 (n : Nat) :
    A1563ReturnChain.a n = a (1870366+4194304*n) := by
  unfold A1563ReturnChain.a a
  simp only [Nat.reducePow]
  omega

theorem producer66 (E : Reserve) (n : Nat) : Transfer (A1563ReturnChain.a n) := by
  rw [includes66]
  exact transferFamily E _

def n4 (w : Nat) := 6+128*(8+32*w)
def s4 (w : Nat) := 21749682105000969487+86454509931071493696*w
def d4 (w : Nat) := 4078065394687681779+16210220612075905068*w

theorem historical (w : Nat) :
    A1563ReturnChain.a (n4 w) = a (4322003486+2^34*w) ∧
    128*s4 w+31=81*A1563ReturnChain.z (n4 w) ∧
    s4 w%288=79 ∧ X (s4 w)+1=2^4*d4 w ∧ d4 w%2=1 ∧
    (3^4*d4 w-1)%4=2 := by
  unfold A1563ReturnChain.a n4 a s4 d4 A1563ReturnChain.z X
  simp only [Nat.reducePow]
  omega

theorem paysH4 (E : Reserve) (w : Nat) :
    Transfer (A1563ReturnChain.a (6+128*(8+32*w))) :=
  producer66 E _

def Family (i : Nat) : Prop := ∃ t, i=a t

theorem support {i : Nat} (h : Family i) : i%2048=1563 := by
  obtain ⟨t,rfl⟩ := h
  unfold a
  omega

theorem away47 {i : Nat} (h : Family i) : ¬A1563Cut47.Row i := by
  obtain ⟨t,rfl⟩ := h
  rintro ⟨s,e⟩
  have q := congrArg (fun x => x%(2^45)) e
  have f (base d y : Nat) (hd : d%(2^45)=0) :
      (base+d*y)%(2^45) = base%(2^45) := by
    rw [Nat.add_mod,Nat.mul_mod,hd,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  change (22379183257115+35184372088832*t)%(2^45) =
      (1358689062181189147+4611686018427387904*s)%(2^45) at q
  rw [f _ _ t (by decide),f _ _ s (by decide)] at q
  contradiction

/-- Subsumption is about membership, not additional mass. -/
theorem includesHit {i : Nat} (h : Hit i) : Family i := by
  cases h with
  | direct t =>
    refine ⟨50940303902+2^52*t,?_⟩
    unfold A1563Clock.a97 a; simp only [Nat.reducePow]; omega
  | change t =>
    refine ⟨68209642014+2^36*t,?_⟩
    unfold A1563Clock.a81 a; simp only [Nat.reducePow]; omega
  | ascend t =>
    refine ⟨3695663646+2^34*t,?_⟩
    unfold A1563Clock.a78 a; simp only [Nat.reducePow]; omega
  | exit n _ | via n _ => exact ⟨_,includes66 n⟩

/-- Additional *local* guard only. Keep all the old filters literally. -/
def LocalExterior : Prop :=
  Outside (fun i => (JointHit i ∨ Phase797 i) ∨ (Hit i ∨ A1563Cut47.Row i) ∨ Family i)

theorem reserve_of_local (rem : LocalExterior) : Reserve :=
  A11OrderedRestoration.restrictOutside
    (fun _ h => h.elim Or.inl (fun r => Or.inr
      (r.elim (fun q => q.elim (fun x => A1563Clock.support x)
        (fun x => A1563Cut47.support x)) (fun h => support h)))) rem

theorem restore (rem : LocalExterior) : A1563Cut47.Remaining47 := by
  intro i prior nf n443 n205 n343 n38 notOld
  by_cases row : Family i
  · obtain ⟨t,rfl⟩ := row
    exact transferFamily (reserve_of_local rem) t
  · exact rem i prior nf n443 n205 n343 n38 (by
      rintro (old | hit | new)
      · exact notOld (Or.inl old)
      · exact notOld (Or.inr hit)
      · exact row new)

theorem local_iff : A1563Cut47.Remaining47 ↔ LocalExterior :=
  ⟨A11OrderedRestoration.restrictOutside
    (fun _ h => h.elim Or.inl (fun hit => Or.inr (Or.inl hit))),restore⟩

theorem convergence_iff_local :
    (∀ n : Nat, 0<n → Converges n) ↔ LocalExterior :=
  A1563Cut47.convergence_iff_remaining.trans local_iff

private theorem bank_phase {i s : Nat} (hi : i%8192=5659)
    (b : A11Favorable.Bank i s) : (s+1)%4=1 := by
  cases b <;> unfold A11Favorable.a at hi <;> omega

private theorem noPrefix {i s : Nat} {b : Bool} (hr : i%2048=1563)
    (p : Base0Direct27.Prefix i s b) : False := by
  cases p <;> omega

private theorem liveAt {i : Nat} (hi : i%8192=5659) (ter : i%3≠2) (no9 : i%54≠9)
    (r38 : ¬A1563R38.Hit i) : Live i := by
  have hr : i%2048=1563 := by omega
  have eligible : Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨u,e⟩; omega
    · rintro ⟨u,e⟩; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;> omega
  have direct : ¬Base0Direct27.Direct i := by
    rintro ⟨_,_,_,_,p,_,_,_⟩
    exact noPrefix hr p
  have no58 : ¬Base0Corte58Q12.Removed58 i := by
    intro hit
    have := Base0Corte58Q12.removed58Phase hit
    omega
  have prior := A7971387.priorNo54 i (by omega) eligible (by omega)
    direct (by omega) (by omega) no9 no58
  have notFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed i := by
    rintro ⟨_,_,s,h,u,row,entry,_,phase⟩
    have residue := bank_phase hi row
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at entry phase; omega
    | succ h =>
      rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at entry
      omega
  have nj : ¬ JointHit i := by
    rintro (h|h)
    · have := CollatzResidualBase0Rank0A111431.support h
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at h
      omega
  exact ⟨⟨prior,notFav,by omega,by omega,by omega,r38⟩,nj,by unfold Phase797; omega⟩

/-- The first historical h=4 input really survives the previous exclusions. -/
theorem freshH4 :
    Live 152066978843032188925467 ∧ ¬Hit 152066978843032188925467 ∧
    ¬A1563Cut47.Row 152066978843032188925467 ∧ Family 152066978843032188925467 := by
  have row : Family 152066978843032188925467 := ⟨4322003486,rfl⟩
  refine ⟨liveAt (by decide) (by decide) (by decide) ?_,?_,away47 row,row⟩
  · rintro ⟨t,e,_⟩
    unfold A1563History.seed at e; omega
  · intro h
    generalize he : (152066978843032188925467 : Nat) = i at h
    cases h with
    | direct t => unfold A1563Clock.a97 at he; simp only [Nat.reducePow] at he; omega
    | change t => unfold A1563Clock.a81 at he; simp only [Nat.reducePow] at he; omega
    | ascend t => unfold A1563Clock.a78 at he; simp only [Nat.reducePow] at he; omega
    | exit n e =>
      have hn : n=1030 := by
        unfold A1563ReturnChain.a at he; simp only [Nat.reducePow] at he; omega
      subst n
      unfold A1563Clock.Free at e
      revert e
      decide
    | via n h =>
      have hn : n=1030 := by
        unfold A1563ReturnChain.a at he; simp only [Nat.reducePow] at he; omega
      subst n
      exact (by decide : A1563ReturnChain.z 1030 % 2048 ≠ 1563) (A1563Clock.support h)

theorem paidWitness (E : Reserve) : Transfer 152066978843032188925467 :=
  paysH4 E 0

end A1563H4

