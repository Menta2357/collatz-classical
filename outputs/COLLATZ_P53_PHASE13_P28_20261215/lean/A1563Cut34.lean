import CollatzResidualBase0Rank0A1563Cut36

/-! Local P34 certificate. Every logical source follows from Reserve, which
excludes the entire row 1563. Both original clocks and their costs are explicit.
The inner 797 and 1917 bridges do not restore their historical exteriors. -/
namespace A1563Cut34

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563Clock (Reserve Hit Live First first_meeting)
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A111431 (Outside)

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def a (t : Nat) := 10993579547+17179869184*t
def u (t : Nat) := 5949947005+9298091736*t
def v (t : Nat) := 105657532411+165112971264*t
def left (t : Nat) := 20081071145+31381059609*t
def middle (t : Nat) := 160648569155+251048476872*t
def right (t : Nat) := 25073027711+39182082048*t

theorem price (t : Nat) :
    a t=10993579547+2^34*t ∧ 0 < u t ∧ u t < a t ∧ a t < v t ∧
    2 < left t ∧ 2 < middle t ∧ 2 < right t ∧ a t < right t := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [a,u,v,left,middle,right] <;> omega

theorem ax (t : Nat) :
    Path (X (a t)) 34 (left t) 21 244086172151 "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEE" := by
  have p : Path 32980738643 34 20081071145 21 244086172151 "OOEEOOOOEEOEOEEEEOOOOOOOOOOOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a t)=32980738643+51539607552*t by unfold X a; omega]
  exact liftAffine (z:=3) p (by decide) (by decide) t

theorem ux (t : Nat) :
    Path (X (u t)) 3 (left t) 2 7 "OEO" := by
  have p : Path 17849841017 3 20081071145 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (u t)=17849841017+27894275208*t by unfold X u; omega]
  exact liftAffine (z:=3486784401) p (by decide) (by decide) t

theorem uy (t : Nat) :
    Path (Y (u t)) 0 (middle t) 0 0 "" := by
  have p : Path 160648569155 0 160648569155 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (u t)=160648569155+251048476872*t by unfold Y u; omega]
  exact liftAffine (z:=251048476872) p (by decide) (by decide) t

theorem vx (t : Nat) :
    Path (X (v t)) 20 (middle t) 12 3107645 "OOEEOEOOEOOEOOEOOOEE" := by
  have p : Path 316972597235 20 160648569155 12 3107645 "OOEEOEOOEOOEOOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (v t)=316972597235+495338913792*t by unfold X v; omega]
  exact liftAffine (z:=472392) p (by decide) (by decide) t

theorem vy (t : Nat) :
    Path (Y (v t)) 10 (right t) 2 11 "OEEOEEEEEE" := by
  have p : Path 2852753375117 10 25073027711 2 11 "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (v t)=2852753375117+4458050224128*t by unfold Y v; omega]
  exact liftAffine (z:=4353564672) p (by decide) (by decide) t

theorem ay (t : Nat) :
    Path (Y (a t)) 21 (right t) 11 34301089 "OEEOEOOEEEEEEEOOOOOOO" := by
  have p : Path 296826647789 21 25073027711 11 34301089 "OEEOEOOEEEEEEEOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (a t)=296826647789+463856467968*t by unfold Y a; omega]
  exact liftAffine (z:=221184) p (by decide) (by decide) t

theorem meetings (t : Nat) :
    orbit (X (a t)) 34 = orbit (X (u t)) 3 ∧
    orbit (Y (u t)) 0 = orbit (X (v t)) 20 ∧
    orbit (Y (v t)) 10 = orbit (Y (a t)) 21 :=
  ⟨(ax t).1.trans (ux t).1.symm,(uy t).1.trans (vx t).1.symm,
    (vy t).1.trans (ay t).1.symm⟩

theorem clocks (t : Nat) :
    (∀ n, First (X (a t)) n → ∃ k, First (X (u t)) k ∧ n=k+31) ∧
    (∀ n, First (Y (u t)) n → ∃ k, First (X (v t)) k ∧ k=n+20) ∧
    (∀ n, First (Y (v t)) n → ∃ k, First (Y (a t)) k ∧ k=n+11) := by
  obtain ⟨l,m,r⟩ := meetings t
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn l (by rw [(ax t).1]; unfold left; omega)
    exact ⟨k,hk,by omega⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn m (by rw [(uy t).1]; unfold middle; omega)
    exact ⟨k,hk,by omega⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn r (by rw [(vy t).1]; unfold right; omega)
    exact ⟨k,hk,by omega⟩

theorem transport (t : Nat) (hu : Transfer (u t)) (hv : Transfer (v t)) :
    Transfer (a t) := by
  obtain ⟨l,m,r⟩ := meetings t
  intro hx
  have h := (converges_shift _ 34).mpr hx
  rw [l] at h
  have y := hu ((converges_shift _ 3).mp h)
  have x := (converges_shift _ 0).mpr y
  rw [m] at x
  have last := (converges_shift _ 10).mpr (hv ((converges_shift _ 20).mp x))
  rw [r] at last
  exact (converges_shift _ 21).mp last


/-- The first alternative excludes the three exceptional source phases. -/
def Safe (i : Nat) : Prop :=
  (i%8=5 ∧ i%54=43 ∧ i%3=1 ∧ i%2048≠797 ∧ i%2048≠1917 ∧ i%256≠205) ∨
  (i%8192=6581 ∧ i%54=51) ∨ (i%8192=7587 ∧ i%54=25) ∨
  (i%2048=1977 ∧ i%54=51)

theorem pointwise (E : Reserve) (i : Nat) (m : Safe i) : Transfer i := by
  unfold Safe at m
  have odd : i%2=1 := by omega
  by_cases ng : Fusion701Pruned.NeighborGuard i
  · rcases ng with ⟨c,k,d,eq,h,p⟩ | ⟨c,k,d,eq,h,p⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable c k d h p).mp
  have el : Eligible0 i := by
    refine ⟨?_,?_,ng⟩
    · rintro ⟨s,e⟩; omega
    · rintro ⟨s,e⟩; omega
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

def w (t : Nat) := 1753991193373+2380311484416*t
def i797 (t : Nat) := 12472826263989+16926659444736*t
def j797 (t : Nat) := 4677309848995+6347497291776*t
def l797 (t : Nat) := 2219895104114+3012581722464*t
def m797 (t : Nat) := 26638741249361+36150980669568*t
def r797 (t : Nat) := 2497381992128+3389154437772*t

theorem wx (t : Nat) :
    Path (X (w t)) 6 (l797 t) 3 29 "OEOOEE" := by
  have p : Path 5261973580121 6 2219895104114 3 29 "OEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (w t)=5261973580121+7140934453248*t by unfold X w; omega]
  exact liftAffine (z:=111577100832) p (by decide) (by decide) t

theorem ix (t : Nat) :
    Path (X (i797 t)) 12 (l797 t) 5 2477 "OEOEOOEEEEEO" := by
  have p : Path 37418478791969 12 2219895104114 5 2477 "OEOEOOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (i797 t)=37418478791969+50779978334208*t by unfold X i797; omega]
  exact liftAffine (z:=12397455648) p (by decide) (by decide) t

theorem iy (t : Nat) :
    Path (Y (i797 t)) 10 (m797 t) 4 101 "OOEOEOEEEE" := by
  have p : Path 336766309127723 10 26638741249361 4 101 "OOEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (i797 t)=336766309127723+457019805007872*t by unfold Y i797; omega]
  exact liftAffine (z:=446308403328) p (by decide) (by decide) t

theorem jx (t : Nat) :
    Path (X (j797 t)) 7 (m797 t) 5 367 "OOEOEOO" := by
  have p : Path 14031929546987 7 26638741249361 5 367 "OOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (j797 t)=14031929546987+19042491875328*t by unfold X j797; omega]
  exact liftAffine (z:=148769467776) p (by decide) (by decide) t

theorem jy (t : Nat) :
    Path (Y (j797 t)) 12 (r797 t) 4 2603 "OEEEOEEOEEEO" := by
  have p : Path 126287365922885 12 2497381992128 4 2603 "OEEEOEEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (j797 t)=126287365922885+171382426877952*t by unfold Y j797; omega]
  exact liftAffine (z:=41841412812) p (by decide) (by decide) t

theorem wy (t : Nat) :
    Path (Y (w t)) 9 (r797 t) 3 79 "OOEEEEOEE" := by
  have p : Path 47357762221091 9 2497381992128 3 79 "OOEEEEOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (w t)=47357762221091+64268410079232*t by unfold Y w; omega]
  exact liftAffine (z:=125524238436) p (by decide) (by decide) t

theorem books797 (s : Nat) :
    orbit (X (w s)) 6 = orbit (X (i797 s)) 12 ∧
    orbit (Y (i797 s)) 10 = orbit (X (j797 s)) 7 ∧
    orbit (Y (j797 s)) 12 = orbit (Y (w s)) 9 :=
  ⟨(wx s).1.trans (ix s).1.symm,(iy s).1.trans (jx s).1.symm,
    (jy s).1.trans (wy s).1.symm⟩

theorem clocks797 (s : Nat) :
    (∀ n, First (X (w s)) n → ∃ k, First (X (i797 s)) k ∧ k=n+6) ∧
    (∀ n, First (Y (i797 s)) n → ∃ k, First (X (j797 s)) k ∧ n=k+3) ∧
    (∀ n, First (Y (j797 s)) n → ∃ k, First (Y (w s)) k ∧ n=k+3) := by
  obtain ⟨l,m,r⟩ := books797 s
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn l (by rw [(wx s).1]; unfold l797; omega)
    exact ⟨k,hk,by omega⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn m (by rw [(iy s).1]; unfold m797; omega)
    exact ⟨k,hk,by omega⟩
  · intro n hn
    obtain ⟨k,hk,h⟩ := first_meeting hn r (by rw [(jy s).1]; unfold r797; omega)
    exact ⟨k,hk,by omega⟩

theorem via797 (E : Reserve) (s : Nat) : Transfer (w s) := by
  have hi := pointwise E (i797 s) (by right; left; unfold i797; omega)
  have hj := pointwise E (j797 s) (by right; right; left; unfold j797; omega)
  obtain ⟨l,m,r⟩ := books797 s
  intro hx
  have h := (converges_shift _ 6).mpr hx
  rw [l] at h
  have y := hi ((converges_shift _ 12).mp h)
  have x := (converges_shift _ 10).mpr y
  rw [m] at x
  have last := (converges_shift _ 12).mpr (hj ((converges_shift _ 7).mp x))
  rw [r] at last
  exact (converges_shift _ 9).mp last

theorem via1917 (E : Reserve) (i : Nat) (ph : i%2048=1917) (ter : i%54=43) :
    Transfer i := by
  let q := i / 2048
  have eq : i = A111917Leaf.rowA q := by unfold A111917Leaf.rowA q; omega
  have link : A111917Leaf.source q = 32*i+25 := by
    unfold A111917Leaf.source
    unfold A111917Leaf.rowA at eq
    omega
  have paid := pointwise E (A111917Leaf.source q) (by right; right; right; omega)
  obtain ⟨x,xx,y,yy⟩ := A111917Leaf.books q
  rw [eq]
  intro hx
  have h := (converges_shift _ 10).mpr hx
  rw [x.1, ← xx.1] at h
  have g := (converges_shift _ 11).mpr (paid ((converges_shift _ 15).mp h))
  rw [yy.1, ← y.1] at g
  exact (converges_shift _ 6).mp g

theorem viaU (E : Reserve) (t : Nat) : Transfer (u t) := by
  have ter : u t%54=43 := by unfold u; omega
  by_cases h : u t%2048=797
  · have eq : u t = w (t/256) := by
      unfold u at h ⊢
      unfold w
      omega
    rw [eq]
    exact via797 E _
  by_cases p : u t%2048=1917
  · exact via1917 E _ p ter
  by_cases q : u t%256=205
  · obtain ⟨s,hs⟩ := (Base0A11Cut205.support_iff _).mpr q
    rw [hs]
    exact A1563Cut36.source205 E s
  apply pointwise E
  left
  exact ⟨by unfold u; omega,ter,by omega,h,p,q⟩

theorem transferFamily (E : Reserve) (t : Nat) : Transfer (a t) :=
  transport t (viaU E t) (A1563Cut36.pointwise E _ (Or.inr (by unfold v; omega)))

theorem includes36 (s : Nat) : A1563Cut36.a s = a (2+4*s) := by
  unfold A1563Cut36.a a
  omega

def Family (i : Nat) : Prop := ∃ t, i=a t

theorem support {i : Nat} (h : Family i) : i%2048=1563 := by
  obtain ⟨t,rfl⟩ := h
  unfold a
  omega

theorem away47 {i : Nat} (h : Family i) : ¬A1563Cut47.Row i := by
  obtain ⟨t,rfl⟩ := h
  rintro ⟨s,e⟩
  have q := congrArg (fun x => x%(2^34)) e
  have f (base d y : Nat) (hd : d%(2^34)=0) :
      (base+d*y)%(2^34) = base%(2^34) := by
    rw [Nat.add_mod,Nat.mul_mod,hd,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  change (10993579547+17179869184*t)%(2^34) =
      (1358689062181189147+4611686018427387904*s)%(2^34) at q
  rw [f _ _ t (by decide),f _ _ s (by decide)] at q
  contradiction

theorem includesFamily {i : Nat} (h : A1563Cut36.Family i) : Family i := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨_,includes36 s⟩

def LocalExterior : Prop :=
  Outside (fun i => (JointHit i ∨ Phase797 i) ∨
    (((Hit i ∨ A1563Cut47.Row i) ∨ A1563H4.Family i) ∨ A1563Cut36.Family i) ∨ Family i)

theorem reserve_of_local (rem : LocalExterior) : Reserve := by
  refine A11OrderedRestoration.restrictOutside ?_ rem
  intro i h
  rcases h with old | (((hit | r) | h4) | p36) | f
  · exact Or.inl old
  · exact Or.inr (A1563Clock.support hit)
  · exact Or.inr (A1563Cut47.support r)
  · exact Or.inr (A1563H4.support h4)
  · exact Or.inr (A1563Cut36.support p36)
  · exact Or.inr (support f)

theorem restore (rem : LocalExterior) : A1563Cut36.LocalExterior := by
  intro i prior nf n443 n205 n343 n38 notOld
  by_cases row : Family i
  · obtain ⟨t,rfl⟩ := row
    exact transferFamily (reserve_of_local rem) t
  · exact rem i prior nf n443 n205 n343 n38 (by
      rintro (old | hit | new)
      · exact notOld (Or.inl old)
      · exact notOld (Or.inr hit)
      · exact row new)

theorem local_iff : A1563Cut36.LocalExterior ↔ LocalExterior :=
  ⟨A11OrderedRestoration.restrictOutside
    (fun _ h => h.elim Or.inl (fun hit => Or.inr (Or.inl hit))),restore⟩

theorem convergence_iff_local :
    (∀ n : Nat, 0<n → Converges n) ↔ LocalExterior :=
  CollatzResidualBase0Rank0A1563Cut36.convergence_iff_remaining.trans local_iff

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

def Gain (i : Nat) : Prop :=
  Live i ∧ ¬Hit i ∧ ¬A1563Cut47.Row i ∧ ¬A1563H4.Family i ∧
    ¬A1563Cut36.Family i ∧ Family i

theorem fresh (t : Nat) (ter : a t%3≠2) (no9 : a t%54≠9)
    (small : a t < 1358689062181189147) (out36 : t%4≠2) : Gain (a t) := by
  have row : Family (a t) := ⟨t,rfl⟩
  have outside : ¬A1563Cut36.Family (a t) := by
    rintro ⟨s,e⟩
    rw [includes36] at e
    unfold a at e
    omega
  have h4 : ¬A1563H4.Family (a t) := fun h => outside (A1563Cut36.includesFamily h)
  refine ⟨liveAt (by unfold a; omega) ter no9 ?_,
    fun h => h4 (A1563H4.includesHit h),away47 row,h4,outside,row⟩
  rintro ⟨s,e,_⟩
  unfold A1563History.seed at e
  omega

theorem fresh1 : Gain 28173448731 :=
  fresh 1 (by decide) (by decide) (by decide) (by decide)

theorem fresh797 : Gain 3240808986139 ∧ u 188%2048=797 :=
  ⟨fresh 188 (by decide) (by decide) (by decide) (by decide),by decide⟩

theorem fresh1917 : Gain 560749393435 ∧ u 32%2048=1917 :=
  ⟨fresh 32 (by decide) (by decide) (by decide) (by decide),by decide⟩

end A1563Cut34

