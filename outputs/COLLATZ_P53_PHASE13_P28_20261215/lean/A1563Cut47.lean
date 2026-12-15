import A1563Clock
import Base0Phase84

/-! A local successor to the clock equivalence. No call to the older Phase84
exterior. Only its four physical paths are reused. -/
namespace A1563Cut47

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open Base0Direct27 (Book)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563History (compose fromPath)
open A1563Clock (Reserve Reduced Hit Live a89 First first_meeting)
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open CollatzResidualBase0Rank0A111431 (Outside)

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def a (t : Nat) := 1358689062181189147+4611686018427387904*t
theorem includes89 (t : Nat) : a89 t = a (1536*t) := by
  unfold a89 a
  omega

def j (t : Nat) := 1725422454154338+5856458868470016*t
def b (t : Nat) := 84+128*j t
def u (t : Nat) := 63+96*j t
def v (t : Nat) := 339+512*j t
def terminal (t : Nat) := 215+324*j t

theorem parameters (t : Nat) :
    j t % 256 = 98 ∧ b t % 2 = 0 ∧
    b t = 220854074131755348+749626735164162048*t ∧
    4*u t = 3*b t ∧ v t = 4*b t+3 ∧
    0 < u t ∧ u t < v t ∧ v t < a t ∧ 2 < terminal t ∧ terminal t < a t := by
  unfold u v terminal b j a
  omega

theorem cutX (t : Nat) :
    Path (X (a t)) 47 (X (b t)) 28 1176466698158365
      "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEOEEEEOOOOOEE" := by
  have p : Path 4076067186543567443 47 662562222395266046 28 1176466698158365
      "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEOEEEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a t)=4076067186543567443+13835058055282163712*t by unfold X a; omega,
      show X (b t)=662562222395266046+2248880205492486144*t by unfold X b j; omega]
  exact liftAffine (z:=98304) p (by decide) (by decide) t

theorem cutY (t : Nat) :
    Path (Y (a t)) 47 (Y (b t)) 28 10823921675226019
      "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEEEOOOOOOOOEO" := by
  have p : Path 36684604678892106989 47 5963060001557394416 28 10823921675226019
      "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEEEOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a t)=36684604678892106989+124515522497539473408*t by unfold Y a; omega,
      show Y (b t)=5963060001557394416+20239921849432375296*t by unfold Y b j; omega]
  exact liftAffine (z:=884736) p (by decide) (by decide) t

theorem priorX (t : Nat) :
    Path (X (a t)) 36 (5584063503973271024+18953525353286467584*t) 23 3886706768303
      "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEO" := by
  have p : Path 4076067186543567443 36 5584063503973271024 23 3886706768303
      "OOEEOOOOEEOEOEEEEOOOOOEEEOOOOOOOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a t)=4076067186543567443+13835058055282163712*t by unfold X a; omega]
  exact liftAffine (z:=201326592) p (by decide) (by decide) t

theorem priorY (t : Nat) :
    Path (Y (a t)) 36 (620451500441474558+2105947261476274176*t) 19 414260789825
      "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEE" := by
  have p : Path 36684604678892106989 36 620451500441474558 19 414260789825
      "OEEOEOOEEEEEEEOOOOOOOOEOEEEEOOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a t)=36684604678892106989+124515522497539473408*t by unfold Y a; omega]
  exact liftAffine (z:=1811939328) p (by decide) (by decide) t

/-- The order at 36 is reversed. At 47 it is the ordinary order.
The even b is a physical intermediate, never queried as an exterior source. -/
theorem orientation (t : Nat) :
    orbit (X (a t)) 36 = 9*orbit (Y (a t)) 36+2 ∧
    orbit (X (a t)) 47 = X (b t) ∧ orbit (Y (a t)) 47 = Y (b t) :=
  ⟨by rw [(priorX t).1,(priorY t).1]; omega,(cutX t).1,(cutY t).1⟩

/-- Full books from the original pair and the two odd auxiliaries. -/
theorem books (t : Nat) :
    Book (X (a t)) 49 (X (u t)) 29 3810875071185751 ∧
    Book (X (v t)) 4 (Y (u t)) 3 23 ∧
    Book (Y (v t)) 7 (terminal t) 1 1 ∧
    Book (Y (a t)) 52 (terminal t) 29 34723564839363305 := by
  have xu : X (u t) = 191+288*j t := by unfold X u; omega
  have yu : Y (u t) = 1721+2592*j t := by unfold Y u; omega
  rw [xu,yu]
  have px := fromPath (cutX t)
  have py := fromPath (cutY t)
  unfold b at px py
  have ax := compose px (fromPath (Base0Phase84.regularAX (j t)))
  have ay := compose py (fromPath (Base0Phase84.regularAY (j t)))
  have vx := fromPath (Base0Phase84.regularVX (j t))
  have vy := fromPath (Base0Phase84.regularVY (j t))
  simp only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at ax ay
  unfold v terminal
  exact ⟨ax,vx,vy,ay⟩

/-- The first arrow saves 49, but traversing the middle meeting from Y(u)
to X(v) adds four. These are two separate clocks. -/
theorem costs (t : Nat) :
    (∀ n, First (X (a t)) n → ∃ s, First (X (u t)) s ∧ n=s+49) ∧
    (∀ n, First (Y (u t)) n → ∃ s, First (X (v t)) s ∧ s=n+4) := by
  obtain ⟨x,m,_⟩ := books t
  constructor
  · intro n hn
    obtain ⟨s,hs,e⟩ := first_meeting (u:=X (u t)) (l:=0) hn x.1
      (by rw [x.1]; unfold X u; omega)
    exact ⟨s,hs,by omega⟩
  · intro n hn
    obtain ⟨s,hs,e⟩ := first_meeting (k:=0) hn m.1.symm
      (by change 2 < Y (u t); unfold Y u; omega)
    exact ⟨s,hs,by omega⟩

def Mask (i : Nat) : Prop :=
  (i%8192=1279 ∧ i%54=45) ∨ (i%8192=1363 ∧ i%54=27)

theorem masks (t : Nat) : Mask (u t) ∧ Mask (v t) := by
  refine ⟨Or.inl ?_,Or.inr ?_⟩ <;> simp only [u,v,j] <;> omega

theorem eligible (i : Nat) (m : Mask i) : Eligible0 i ∧ i%2048≠1563 := by
  unfold Mask at m
  refine ⟨⟨?_,?_,?_⟩,by omega⟩
  · rintro ⟨s,e⟩; omega
  · rintro ⟨s,e⟩; omega
  · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;> omega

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

/-- The two premises are exactly the two forward transfers used. -/
theorem transport (t : Nat) (hu : Transfer (u t)) (hv : Transfer (v t)) :
    Transfer (a t) := by
  obtain ⟨x,m,r,y⟩ := books t
  intro hx
  have xu := (converges_shift _ 49).mpr hx
  rw [x.1] at xu
  have yu := hu xu
  rw [← m.1] at yu
  have yv := hv ((converges_shift _ 4).mp yu)
  have last := (converges_shift _ 7).mpr yv
  rw [r.1,← y.1] at last
  exact (converges_shift _ 52).mp last

theorem transferFamily (E : Reserve) (t : Nat) : Transfer (a t) :=
  transport t (pointwise E _ (masks t).1) (pointwise E _ (masks t).2)

theorem pays89 (E : Reserve) (t : Nat) : Transfer (a89 t) := by
  rw [includes89]
  exact transferFamily E _

def Row (i : Nat) : Prop := ∃ t, i=a t

theorem support {i : Nat} (h : Row i) : i%2048=1563 := by
  obtain ⟨t,rfl⟩ := h
  unfold a
  omega

private theorem fixed (base step t : Nat) (hs : step % (2^62) = 0) :
    (base+step*t)%(2^62) = base%(2^62) := by
  rw [Nat.add_mod,Nat.mul_mod,hs,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

theorem disjoint {i : Nat} (row : Row i) : ¬Hit i := by
  obtain ⟨t,eq⟩ := row
  have phase : i%(2^62)=1358689062181189147 := by
    rw [eq,a]
    exact fixed _ _ _ (by decide)
  intro hi
  cases hi <;>
    simp only [A1563Clock.a97,A1563Clock.a81,A1563Clock.a78,
      A1563ReturnChain.a] at phase <;>
    rw [fixed _ _ _ (by decide)] at phase <;> contradiction

def Remaining47 : Prop :=
  Outside (fun i => (JointHit i ∨ Phase797 i) ∨ (Hit i ∨ Row i))

theorem reserve_of_remaining (rem : Remaining47) : Reserve :=
  A11OrderedRestoration.restrictOutside
    (fun _ h => h.elim Or.inl (fun r => Or.inr
      (r.elim (fun h => A1563Clock.support h) (fun h => support h)))) rem

theorem restore (rem : Remaining47) : Reduced := by
  intro i prior nf n443 n205 n343 n38 notOld
  by_cases row : Row i
  · obtain ⟨t,rfl⟩ := row
    exact transferFamily (reserve_of_remaining rem) t
  · exact rem i prior nf n443 n205 n343 n38 (by
      rintro (old | hit | new)
      · exact notOld (Or.inl old)
      · exact notOld (Or.inr hit)
      · exact row new)

theorem remaining_iff : Reduced ↔ Remaining47 :=
  ⟨A11OrderedRestoration.restrictOutside
    (fun _ h => h.elim Or.inl (fun hit => Or.inr (Or.inl hit))),restore⟩

theorem parent_iff :
    CollatzResidualBase0Rank0A11797.Remaining0 ↔ Remaining47 :=
  A1563Clock.remaining_iff.trans remaining_iff

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining47 :=
  A1563Clock.convergence_iff_reduced.trans remaining_iff

/-- This index was still admitted by the previous guard. -/
theorem fresh :
    Live 1358689062181189147 ∧ ¬Hit 1358689062181189147 ∧
    Row 1358689062181189147 :=
  ⟨A1563Clock.pending89.1,A1563Clock.pending89.2,0,rfl⟩

theorem paidWitness (E : Reserve) : Transfer 1358689062181189147 :=
  transferFamily E 0

end A1563Cut47

