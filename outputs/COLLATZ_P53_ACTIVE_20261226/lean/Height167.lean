import MaskEight
namespace Height167
open Mask167
open RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 800000000
set_option maxRecDepth 16384




open MaskEight (mid hi)
theorem adaptive (h u m : Nat) (eq : u+1=2^h*m) (ok : 3^h*m%4=3) :
    Converges (3*u+2) → Converges u := by
  induction h generalizing u m with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at eq ok
    have z := shift_meet ⟨8,12⟩ 2 ⟨2,4⟩ 2 (by decide +kernel) (u/4)
    dsimp [Prog.at] at z
    rwa [show 8+12*(u/4)=3*u+2 by omega, show 2+4*(u/4)=u by omega] at z
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq ok
    rw [show 2^h*(2*m)=2*(2^h*m) by ac_rfl] at eq
    have step := ih (3*(u/2)+2) (3*m) (by
      rw [show 2^h*(3*m)=3*(2^h*m) by ac_rfl]
      omega) ok
    have l := shift_meet ⟨5,6⟩ 1 ⟨8,9⟩ 0 (by decide +kernel) (u/2)
    have r := shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) (u/2)
    dsimp [Prog.at] at l r
    rw [show 5+6*(u/2)=3*u+2 by omega,
        show 8+9*(u/2)=3*(3*(u/2)+2)+2 by omega] at l
    rw [show 1+2*(u/2)=u by omega, show 2+3*(u/2)=3*(u/2)+2 by omega] at r
    exact fun a => r (step (l a))

def New (t : Nat) := ∃ h m : Nat,
    mid.at t+1=2^(7+h)*m ∧ 3^(7+h)*m%4=3
theorem guard {t : Nat} (ht : New t) : t%128=34 := by
  obtain ⟨h,m,e,_⟩ := ht
  dsimp [mid,Prog.at] at e
  rw [Nat.pow_add,Nat.mul_assoc] at e
  omega
theorem tail (t : Nat) (ht : New t) : Converges (hi.at t) → Converges (mid.at t) := by
  obtain ⟨h,m,e,r⟩ := ht
  rw [show hi.at t=3*mid.at t+2 by dsimp [mid,hi,Prog.at]; omega]
  exact adaptive _ _ _ e r
def org (t : Nat) := Var167.org (5,8) t
def Extra (i : Nat) := ∃ t, New t ∧ i=org t
def Candidate (i : Nat) := MaskEight.Candidate i ∨ Extra i
def Union (i : Nat) := MaskEight.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,_,rfl⟩
  · exact MaskEight.residue old
  · unfold org Var167.org Exit167.a; dsimp; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (5,8) p)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d
theorem route (t : Nat) (ht : New t) (get : Get (org t)) : Transfer (org t) := by
  let j : Prog := ⟨3005628401099208584761,4371823119477393063936⟩
  let p : Prog := ⟨10957366003328685588469,15937986879685052596224⟩
  let b : Prog := ⟨66867160168497407784,97261323672455430408⟩
  let c : Prog := ⟨601804441516476670062,875351913052098873672⟩
  have jo : ¬Union (j.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,j] at hh
    omega
  have po : ¬Union (p.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have jj := pay (p:=j) (by decide +kernel) jo get
  have pp := pay (p:=p) (by decide +kernel) po get
  have l := shift_meet (xp b) 3 (xp j) 18 (by decide +kernel) t
  have r := shift_meet (yp j) 18 hi 0 (by decide +kernel) t
  have z := shift_meet mid 0 (yp b) 3 (by decide +kernel) t
  have x := shift_meet (xp c) 3 (xp p) 69 (by decide +kernel) t
  have y := shift_meet (yp p) 69 (yp c) 3 (by decide +kernel) t
  rw [xp_at,xp_at] at l x
  rw [yp_at,yp_at] at y
  rw [yp_at] at r z
  apply Exit167.odd (5+8*t)
  · rw [show Exit167.b (5+8*t) = b.at t by dsimp [Exit167.b,b,Prog.at]; omega]
    exact fun h => z (tail t ht (r (jj (l h))))
  · rw [show Exit167.c (5+8*t) = c.at t by dsimp [Exit167.c,c,Prog.at]; omega]
    exact fun h => y (pp (x h))
theorem priced (t : Nat) (h : New t) (ih : Below (org t)) : Transfer (org t) :=
  route t h (fun i l _ _ d => ih i l d)
theorem fresh (w : Nat) (hw : New w) : LiveNow (org w) ∧ ¬MaskEight.Candidate (org w) := by
  have pf := Leaf970.prior (5,8) w (by decide +kernel)
  have hh := guard hw
  refine ⟨pf.1,?_⟩
  rintro (((((((((old|⟨j,hj,t,e⟩)|⟨t,e⟩)|⟨q,t,hq,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,ht,e⟩)
  · exact pf.2 old
  · have ok : Var167.keys.all (fun r => decide (r.1%2=0 ∧ r.2%2=0))=true := by decide +kernel
    have par : j.1%2=0 ∧ j.2%2=0 := of_decide_eq_true (List.all_eq_true.mp ok j hj)
    have he : j.2*t%2=0 := by rw [Nat.mul_mod,par.2]; simp
    unfold org Var167.org Exit167.a at e
    dsimp at e
    omega
  · unfold org Var167.org Leaf970.org Exit167.a at e
    dsimp at e
    omega
  · unfold org Var167.org Norm11.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org Sign167.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org C35.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org Imb43.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org Anchor2651.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org Comp2635.org Exit167.a at e; dsimp at e; omega
  · have g := ht.1
    unfold MaskEight.Good at g
    unfold org MaskEight.org Var167.org Exit167.a at e
    dsimp at e
    omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬MaskEight.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(fresh w hw).1,(fresh w hw).2,.inr ⟨w,hw,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))))))))))))))
  · intro f
    apply MaskEight.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,hw,rfl⟩ := h
      apply route w hw
      intro j live old out _
      apply f j live
      rintro (((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr s)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr a))))))
      · exact out (.inl (.inl (.inl (.inl (.inr b)))))
      · exact out (.inl (.inl (.inl (.inr cc))))
      · exact out (.inl (.inl (.inr dd)))
      · exact out (.inl (.inr ee))
      · exact out (.inr ff)
    · exact f i l (fun z => z.elim o h)
end Height167
