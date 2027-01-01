import Height167
namespace Q167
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

theorem descend (n d : Nat) (ok : (3^n*d)%16=2) :
    Converges (2+3*(4^n*d)) → Converges (1+4^n*d) := by
  induction n generalizing d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at ok ⊢
    have z := shift_meet ⟨8,48⟩ 4 ⟨3,16⟩ 4 (by decide +kernel) (d/16)
    dsimp [Prog.at] at z
    rwa [show 8+48*(d/16)=2+3*d by omega, show 3+16*(d/16)=1+d by omega] at z
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at ok
    rw [Nat.pow_succ,Nat.mul_assoc,show 4^n*(4*d)=4*(4^n*d) by ac_rfl]
    have step := ih (3*d) ok
    rw [show 4^n*(3*d)=3*(4^n*d) by ac_rfl] at step
    have l := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) (4^n*d)
    have r := shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^n*d)
    dsimp [Prog.at] at l r
    rw [show 3*(4*(4^n*d))=12*(4^n*d) by omega]
    rw [show 3*(3*(4^n*d))=9*(4^n*d) by omega] at step
    exact fun a => r (step (l a))

def GoodQ (q : Nat) := ∃ s n d : Nat, q=2+4*s ∧ 1+3*s=4^n*d ∧ (3^n*d)%16=2
theorem bridge (q : Nat) (hq : GoodQ q) : Converges (9*q+2) → Converges q := by
  obtain ⟨s,n,d,rfl,e,ok⟩ := hq
  have f := descend n d ok
  rw [← e] at f
  have l := shift_meet ⟨20,36⟩ 2 ⟨5,9⟩ 0 (by decide +kernel) s
  have r := shift_meet ⟨2,3⟩ 0 ⟨2,4⟩ 2 (by decide +kernel) s
  dsimp [Prog.at] at l r
  rw [show 2+3*(1+3*s)=5+9*s by omega,show 1+(1+3*s)=2+3*s by omega] at f
  rw [show 9*(2+4*s)+2=20+36*s by omega]
  exact fun a => r (f (l a))

theorem adaptive (h u m q : Nat) (eq : u+1=2^h*m) (ok : 3^h*m=4*q+1) (hq : GoodQ q) :
    Converges (3*u+2) → Converges u := by
  induction h generalizing u m with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at eq ok
    have z := shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) q
    have r := shift_meet ⟨0,1⟩ 0 ⟨0,4⟩ 2 (by decide +kernel) q
    dsimp [Prog.at] at z r
    rw [show u=4*q by omega, show 3*(4*q)+2=2+12*q by omega]
    rw [show 2+9*q=9*q+2 by omega] at z
    exact fun a => (bridge q hq (z a) |> fun b => by simpa using r (by simpa using b))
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



theorem uniqueOdd (h k m n : Nat) (e : 2^h*m=2^k*n)
    (a : m%2=1) (b : n%2=1) : h=k ∧ m=n := by
  induction h generalizing k with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e
    cases k with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at e; omega
    | succ k => rw [Nat.pow_succ,Nat.mul_assoc,show 2^k*(2*n)=2*(2^k*n) by ac_rfl] at e; omega
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,show 2^h*(2*m)=2*(2^h*m) by ac_rfl] at e
    cases k with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at e; omega
    | succ k =>
      rw [Nat.pow_succ,Nat.mul_assoc,show 2^k*(2*n)=2*(2^k*n) by ac_rfl] at e
      have z := ih k (by omega)
      omega
theorem oddFactor (a b : Nat) (h : a*b%2=1) : b%2=1 := by
  rw [Nat.mul_mod] at h
  by_cases e : b%2=0
  · simp [e] at h
  · omega
def New (t : Nat) := ∃ h m q : Nat,
    mid.at t+1=2^(7+h)*m ∧ 3^(7+h)*m=4*q+1 ∧ GoodQ q
theorem guard {t : Nat} (ht : New t) : t%128=34 := by
  obtain ⟨h,m,q,e,_⟩ := ht
  dsimp [mid,Prog.at] at e
  rw [Nat.pow_add,Nat.mul_assoc] at e
  omega
theorem tail (t : Nat) (ht : New t) : Converges (hi.at t) → Converges (mid.at t) := by
  obtain ⟨h,m,q,e,r,g⟩ := ht
  rw [show hi.at t=3*mid.at t+2 by dsimp [mid,hi,Prog.at]; omega]
  exact adaptive _ _ _ _ e r g
def org (t : Nat) := Var167.org (5,8) t
def Extra (i : Nat) := ∃ t, New t ∧ i=org t
def Candidate (i : Nat) := Height167.Candidate i ∨ Extra i
def Union (i : Nat) := Height167.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,_,rfl⟩
  · exact Height167.residue old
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
theorem fresh (w : Nat) (hw : New w) : LiveNow (org w) ∧ ¬Height167.Candidate (org w) := by
  have pf := Leaf970.prior (5,8) w (by decide +kernel)
  have hh := guard hw
  refine ⟨pf.1,?_⟩
  rintro ((((((((((old|⟨j,hj,t,e⟩)|⟨t,e⟩)|⟨q,t,hq,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,ht,e⟩)|⟨t,hn,e⟩)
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
  · unfold org Height167.org Var167.org Exit167.a at e
    dsimp at e
    have eq : w=t := by omega
    subst t
    obtain ⟨h,m,q,a,b,_⟩ := hw
    obtain ⟨k,n,c,d⟩ := hn
    obtain ⟨f,g⟩ := uniqueOdd _ _ _ _ (a.symm.trans c) (oddFactor (3^(7+h)) m (by omega)) (oddFactor (3^(7+k)) n (by omega))
    rw [f,g] at b
    omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Height167.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(fresh w hw).1,(fresh w hw).2,.inr ⟨w,hw,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))))))))
  · intro f
    apply Height167.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,hw,rfl⟩ := h
      apply route w hw
      intro j live old out _
      apply f j live
      rintro ((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr a)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr b))))))
      · exact out (.inl (.inl (.inl (.inl (.inr cc)))))
      · exact out (.inl (.inl (.inl (.inr dd))))
      · exact out (.inl (.inl (.inr ee)))
      · exact out (.inl (.inr ff))
      · exact out (.inr gg)
    · exact f i l (fun z => z.elim o h)
end Q167
