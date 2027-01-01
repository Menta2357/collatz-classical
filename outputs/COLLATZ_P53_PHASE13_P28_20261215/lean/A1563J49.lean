import CollatzResidualBase0Rank0A1563J33P34

namespace A1563J49

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open A1563Clock (Reserve Hit Live First first_meeting)
open CollatzResidualBase0Rank0A111431 (Outside)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def a (v : Nat) : Nat := 3151121713874646555+2722258935367507707706996859454145691648*v
def s (v : Nat) : Nat := 30906676069687+26700325386594577080699434518249056*v
def t (v : Nat) : Nat := 1156387407655635+999004874796232435792454645339652096*v
def r (n : Nat) : Nat := 2784745047727789965157685915276414139+4050538251240421767501662362472153088*n
def K1 (v : Nat) : Nat := 234697571404193+202755595904452569706561330872953769*v
def K2 (v : Nat) : Nat := 834480253881569+720908785438053581178884731992724512*v
def K3 (v : Nat) : Nat := 7235582143430+6250830634630280505403799942086656*v
def K2e (n : Nat) : Nat := 1254550249658800275059480252160316304+1824800363140073127359051977856583921*n

theorem ax (v : Nat) :
    Path (X (a v)) 131 (K1 v) 73 4207804645790715412419966878755573528423 "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEOEEEEOOOOOEEEOOOOOEOOOEEOOOEOEEOOEOEEEOEOOOEEOOOOOEEEEEOOOEEEEOOEOEEOOOEOEEOEOEOOEEOOEEOEEOOOOEE" := by
  have base : Path 9453365141623939667 131 234697571404193 73 4207804645790715412419966878755573528423 "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEOEEEEOOOOOEEEOOOOOEOOOEEOOOEOEEOOEOEEEOEOOOEEOOOOOEEEEEOOOEEEEOOEOEEOOOEOEEOEOEOOEEOOEEOEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a v)=9453365141623939667+8166776806102523123120990578362437074944*v by simp only [X,Y,a,s,t,r] <;> omega,
      show K1 v=234697571404193+202755595904452569706561330872953769*v by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=3) base (by decide) (by decide) v

theorem sx (v : Nat) :
    Path (X (s v)) 5 (K1 v) 4 73 "OOOEO" := by
  have base : Path 92720028209063 5 234697571404193 4 73 "OOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (s v)=92720028209063+80100976159783731242098303554747168*v by simp only [X,Y,a,s,t,r] <;> omega,
      show K1 v=234697571404193+202755595904452569706561330872953769*v by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=2503155504993241601315571986085849) base (by decide) (by decide) v

theorem sy (v : Nat) :
    Path (Y (s v)) 0 (K2 v) 0 0 "" := by
  have base : Path 834480253881569 0 834480253881569 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (s v)=834480253881569+720908785438053581178884731992724512*v by simp only [X,Y,a,s,t,r] <;> omega,
      show K2 v=834480253881569+720908785438053581178884731992724512*v by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=720908785438053581178884731992724512) base (by decide) (by decide) v

theorem tx (v : Nat) :
    Path (X (t v)) 29 (K2 v) 17 775435087 "OOEOOEOEEOOOOOOEEOOOOEOEEEEEO" := by
  have base : Path 3469162222966907 29 834480253881569 17 775435087 "OOEOOEOEEOOOOOOEEOOOOEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (t v)=3469162222966907+2997014624388697307377363936018956288*v by simp only [X,Y,a,s,t,r] <;> omega,
      show K2 v=834480253881569+720908785438053581178884731992724512*v by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=5582374752291845730277456224) base (by decide) (by decide) v

theorem ty (v : Nat) :
    Path (Y (t v)) 20 (K3 v) 5 629585 "OEEEEEEEOEEEEEEOOOEE" := by
  have base : Path 31222460006702165 20 7235582143430 5 629585 "OEEEEEEEOEEEEEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (t v)=31222460006702165+26973131619498275766396275424170606592*v by simp only [X,Y,a,s,t,r] <;> omega,
      show K3 v=7235582143430+6250830634630280505403799942086656*v by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=25723582858560825125118518280192) base (by decide) (by decide) v

theorem ay (v : Nat) :
    Path (Y (a v)) 117 (K3 v) 59 96871432557799026126749782445142625 "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEEEOOOOOOOOEOEEEEOOEEOEOOOEOOEEEOOOEEEEOOEEOEEEOEOOOEEOOEEOEEEOOOEEOEOOOEOOEEEEEEEO" := by
  have base : Path 85080286274615457005 117 7235582143430 59 96871432557799026126749782445142625 "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEEEOOOOOOOOEOEEEEOOEEOEOOOEOOEEEOOOEEEEOOEEOEEEOEOOOEEOOEEOEEEOOOEEOEOOOEOOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a v)=85080286274615457005+73500991254922708108088915205261933674496*v by simp only [X,Y,a,s,t,r] <;> omega,
      show K3 v=7235582143430+6250830634630280505403799942086656*v by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=442368) base (by decide) (by decide) v

theorem rx (n : Nat) :
    Path (X (r n)) 13 (K1 (11+16*n)) 7 10831 "OOEEOEEOOOOEE" := by
  have base : Path 8354235143183369895473057745829242419 13 2230311554948978266772409337173895652 7 10831 "OOEEOEEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (r n)=8354235143183369895473057745829242419+12151614753721265302504987087416459264*n by simp only [X,Y,a,s,t,r] <;> omega,
      show K1 (11+16*n)=2230311554948978266772409337173895652+3244089534471241115304981293967260304*n by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=1483351410366365393372190806569392) base (by decide) (by decide) n

theorem ry (n : Nat) :
    Path (Y (r n)) 17 (K2e n) 7 60337 "OEEOEEOEOOEEEOOEE" := by
  have base : Path 75188116288650329059257519712463181773 17 1254550249658800275059480252160316304 7 60337 "OEEOEEOEOOEEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (r n)=75188116288650329059257519712463181773+109364532783491387722544883786748133376*n by simp only [X,Y,a,s,t,r] <;> omega,
      show K2e n=1254550249658800275059480252160316304+1824800363140073127359051977856583921*n by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=834385168331080533771857328695283) base (by decide) (by decide) n

theorem txe (n : Nat) :
    Path (X (t (11+16*n))) 38 (K2e n) 21 259841866751 "OOEOOEOEEOOOOOOEEOOOOEOEEEEEOOEOEOEEEO" := by
  have base : Path 32967160868275670381154472458431486075 38 1254550249658800275059480252160316304 21 259841866751 "OOEOOEOEEOOOOOOEEOOOOEOEEEEEOOEOEOEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (t (11+16*n))=32967160868275670381154472458431486075+47952233990219156918037822976303300608*n by simp only [X,Y,a,s,t,r] <;> omega,
      show K2e n=1254550249658800275059480252160316304+1824800363140073127359051977856583921*n by simp only [K1,K2,K3,K2e] <;> omega]
  exact liftAffine (z:=174449211009120179071170507) base (by decide) (by decide) n


def Family (i : Nat) : Prop := ∃ v, i=a v

theorem support {i : Nat} (h : Family i) : i%2048=1563 := by
  obtain ⟨v,rfl⟩ := h
  unfold a
  omega

def Old (i : Nat) : Prop :=
  A1563P53J33Adapter.Old i ∨ CollatzResidualBase0Rank0A1563J33P34.Added i

def LocalExterior : Prop := Outside (fun i => Old i ∨ Family i)

theorem reserve_of_local (rem : LocalExterior) : Reserve := by
  refine A11OrderedRestoration.restrictOutside ?_ rem
  intro i h
  rcases h with ((old | (((hit | row) | h4) | h36)) | (p34 | j33)) | j49
  · exact Or.inl old
  · exact Or.inr (A1563Clock.support hit)
  · exact Or.inr (A1563Cut47.support row)
  · exact Or.inr (A1563H4.support h4)
  · exact Or.inr (A1563Cut36.support h36)
  · exact Or.inr (A1563Cut34.support p34)
  · exact Or.inr (A1563P53J33Adapter.support j33)
  · exact Or.inr (support j49)

theorem sourcePhases (v n : Nat) :
    s v%32=23 ∧ s v%54=19 ∧
    t v%2048=723 ∧ t v%54=27 ∧
    r n%2048=1211 ∧ r n%54=3 := by
  unfold s t r
  omega

theorem ordinaryGuard (v : Nat) (hv : v%16≠11) : s v%512≠343 := by
  have reduction : s v%512 = (311+96*(v%512))%512 := by
    unfold s
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,Nat.reduceMod]
  rw [reduction]
  omega

theorem priceOrd (v : Nat) :
    0<s v ∧ s v<a v ∧ 0<t v ∧ t v<a v := by
  unfold a s t
  omega

theorem priceException (n : Nat) :
    0<r n ∧ r n<a (11+16*n) ∧
    0<t (11+16*n) ∧ t (11+16*n)<a (11+16*n) := by
  unfold a r t
  omega

private theorem sourcePrior {i : Nat}
    (phase32 : i%32=23 ∨ i%32=19 ∨ i%32=27)
    (phase54 : i%54=19 ∨ i%54=27 ∨ i%54=3)
    (no343 : i%512≠343) (direct : ¬Base0Direct27.Direct i) :
    CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := by
  have eligible : Eligible0 i := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨b,e⟩; omega
    · rintro ⟨b,e⟩; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;> omega
  have no58 : ¬Base0Corte58Q12.Removed58 i := by
    intro hit
    have hp := Base0Corte58Q12.removed58Phase hit
    omega
  exact A7971387.priorNo54 i (by omega) eligible (by omega) direct
    (by omega) (by omega) (by omega) no58

private theorem sourceOutside {i : Nat}
    (phase32 : i%32=23 ∨ i%32=19 ∨ i%32=27)
    (no1563 : i%2048≠1563)
    (no1431 : ¬CollatzResidualBase0Rank0A111431.Hit i) :
    ¬(Old i ∨ Family i) := by
  rintro (old | j49)
  · rcases old with ((joint | p797) | (((hit | row) | h4) | h36)) | (p34 | j33)
    · rcases joint with h1431 | rows
      · exact no1431 h1431
      · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
          A11OrderedRestoration.Row1387 at rows
        omega
    · unfold Phase797 at p797
      omega
    · exact no1563 (A1563Clock.support hit)
    · exact no1563 (A1563Cut47.support row)
    · exact no1563 (A1563H4.support h4)
    · exact no1563 (A1563Cut36.support h36)
    · exact no1563 (A1563Cut34.support p34)
    · exact no1563 (A1563P53J33Adapter.support j33)
  · exact no1563 (support j49)

theorem paySource (rem : LocalExterior) (i : Nat)
    (phase32 : i%32=23 ∨ i%32=19 ∨ i%32=27)
    (phase54 : i%54=19 ∨ i%54=27 ∨ i%54=3)
    (no1563 : i%2048≠1563) (no443 : i%2048≠443)
    (no343 : i%512≠343) : Transfer i := by
  by_cases hit1431 : CollatzResidualBase0Rank0A111431.Hit i
  · exact CollatzResidualBase0Rank0A111431.paid
      (A1563Clock.safe_sources (reserve_of_local rem)) i hit1431
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have prior := sourcePrior phase32 phase54 no343 direct
  exact rem i prior fav no443 (by omega) no343
    (fun h => no1563 (A1563R38.support h))
    (sourceOutside phase32 no1563 hit1431)

theorem payS (rem : LocalExterior) (v : Nat) (hv : v%16≠11) : Transfer (s v) := by
  have h := sourcePhases v 0
  exact paySource rem _ (Or.inl h.1) (Or.inl h.2.1)
    (by have hp := h.1; omega) (by have hp := h.1; omega)
    (ordinaryGuard v hv)

theorem payT (rem : LocalExterior) (v : Nat) : Transfer (t v) := by
  have h := sourcePhases v 0
  exact paySource rem _ (Or.inr (Or.inl (by omega)))
    (Or.inr (Or.inl h.2.2.2.1)) (by omega) (by omega) (by omega)

theorem payR (rem : LocalExterior) (n : Nat) : Transfer (r n) := by
  have h := sourcePhases 0 n
  exact paySource rem _ (Or.inr (Or.inr (by omega)))
    (Or.inr (Or.inr h.2.2.2.2.2)) (by omega) (by omega) (by omega)

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

theorem transportOrd (v : Nat) (ps : Transfer (s v))
    (pt : Transfer (t v)) : Transfer (a v) := by
  intro hx
  have k1 := (pathConv (ax v)).mp hx
  have sx0 := (pathConv (sx v)).mpr k1
  have sy0 := ps sx0
  have k2 := (pathConv (sy v)).mp sy0
  have tx0 := (pathConv (tx v)).mpr k2
  have ty0 := pt tx0
  have k3 := (pathConv (ty v)).mp ty0
  exact (pathConv (ay v)).mpr k3

theorem transportException (n : Nat) (pr : Transfer (r n))
    (pt : Transfer (t (11+16*n))) : Transfer (a (11+16*n)) := by
  intro hx
  have k1 := (pathConv (ax (11+16*n))).mp hx
  have rx0 := (pathConv (rx n)).mpr k1
  have ry0 := pr rx0
  have k2 := (pathConv (ry n)).mp ry0
  have tx0 := (pathConv (txe n)).mpr k2
  have ty0 := pt tx0
  have k3 := (pathConv (ty (11+16*n))).mp ty0
  exact (pathConv (ay (11+16*n))).mpr k3

theorem transferFamily (rem : LocalExterior) (v : Nat) : Transfer (a v) := by
  by_cases exceptional : v%16=11
  · have eq : v=11+16*(v/16) := by omega
    rw [eq]
    exact transportException (v/16) (payR rem _) (payT rem _)
  · exact transportOrd v (payS rem v exceptional) (payT rem v)

theorem debit126 (v τ : Nat) (ht : First (X (a v)) τ) :
    ∃ k, First (X (s v)) k ∧ τ=k+126 := by
  have same := (ax v).1.trans (sx v).1.symm
  obtain ⟨k,hk,eq⟩ := first_meeting ht same
    (by rw [(ax v).1]; unfold K1; omega)
  exact ⟨k,hk,by omega⟩

theorem debit118 (n τ : Nat) (ht : First (X (a (11+16*n))) τ) :
    ∃ k, First (X (r n)) k ∧ τ=k+118 := by
  have same := (ax (11+16*n)).1.trans (rx n).1.symm
  obtain ⟨k,hk,eq⟩ := first_meeting ht same
    (by rw [(ax (11+16*n)).1]; unfold K1; omega)
  exact ⟨k,hk,by omega⟩

theorem restore (rem : LocalExterior) :
    CollatzResidualBase0Rank0A1563J33P34.Remaining0 := by
  change Outside Old
  intro i prior nf n443 n205 n343 n38 notOld
  by_cases hit : Family i
  · obtain ⟨v,rfl⟩ := hit
    exact transferFamily rem v
  · exact rem i prior nf n443 n205 n343 n38 (by
      rintro (old | fresh)
      · exact notOld old
      · exact hit fresh)

theorem local_iff :
    CollatzResidualBase0Rank0A1563J33P34.Remaining0 ↔ LocalExterior :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h),restore⟩

theorem pending3 : Live 3 ∧ ¬(Old 3 ∨ Family 3) := by
  obtain ⟨hl,old⟩ := CollatzResidualBase0Rank0A1563J33P34.pending3
  refine ⟨hl,?_⟩
  rintro (prior | h49)
  · exact old prior
  · exact (by decide : (3 : Nat)%2048≠1563) (support h49)

private theorem noPrefix1563 {i v : Nat} {rev : Bool}
    (phase : i%2048=1563) (pre : Base0Direct27.Prefix i v rev) : False := by
  cases pre <;> omega

private theorem bank_phase {i j : Nat} (hi : i%8192=5659)
    (row : A11Favorable.Bank i j) : (j+1)%4=1 := by
  cases row <;> unfold A11Favorable.a at hi <;> omega

theorem fresh0 : Live (a 0) ∧ ¬Old (a 0) ∧ Family (a 0) := by
  have phase : a 0%2048=1563 := by decide
  have hi : a 0%8192=5659 := by decide
  have eligible : Eligible0 (a 0) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨b,e⟩; unfold a at e; omega
    · rintro ⟨b,e⟩; unfold a at e; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;>
        (unfold a at e; omega)
  have direct : ¬Base0Direct27.Direct (a 0) := by
    rintro ⟨v,rev,h,c,pre,entry,odd,good⟩
    exact noPrefix1563 phase pre
  have no58 : ¬Base0Corte58Q12.Removed58 (a 0) := by
    intro hit
    have hp := Base0Corte58Q12.removed58Phase hit
    unfold a at hp
    omega
  have prior := A7971387.priorNo54 (a 0) (by decide)
    eligible (by decide) direct (by decide) (by decide) (by decide) no58
  have notFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed (a 0) := by
    rintro ⟨_,_,j,h,u,row,entry,odd,good⟩
    have residue := bank_phase hi row
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at entry good; omega
    | succ h =>
        rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at entry
        omega
  have n38 : ¬A1563R38.Hit (a 0) := by
    rintro ⟨u,eq,_⟩
    unfold A1563History.seed a at eq
    omega
  have nj : ¬JointHit (a 0) := by
    rintro (h|h)
    · have hp := CollatzResidualBase0Rank0A111431.support h
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at h
      omega
  have live : Live (a 0) :=
    ⟨⟨prior,notFav,by omega,by omega,by omega,n38⟩,nj,
      by unfold Phase797; omega⟩
  have n36 : ¬A1563Cut36.Family (a 0) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut36.a a at eq
    omega
  have n47 : ¬A1563Cut47.Row (a 0) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut47.a a at eq
    omega
  have n4 : ¬A1563H4.Family (a 0) :=
    fun h => n36 (A1563Cut36.includesFamily h)
  have nh : ¬Hit (a 0) := fun h => n4 (A1563H4.includesHit h)
  have n34 : ¬A1563Cut34.Family (a 0) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut34.a a at eq
    omega
  have n33 : ¬A1563P53J33Adapter.Family (a 0) := by
    rintro ⟨u,eq⟩
    unfold P53J33.a a at eq
    omega
  refine ⟨live,?_,⟨0,rfl⟩⟩
  rintro ((old | (((hit | row) | h4) | h36)) | (p34 | j33))
  · rcases old with joint | p797
    · exact nj joint
    · exact live.2.2 p797
  · exact nh hit
  · exact n47 row
  · exact n4 h4
  · exact n36 h36
  · exact n34 p34
  · exact n33 j33

end A1563J49
