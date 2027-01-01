import ShadowQEven
import K16Iff
namespace ShadowLow
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768



open Rest28Shadow34 (a ad m)

open Rest28Triple (Get)



open RecursiveK16 (Q)
open QAutomaton (Tracks initial run hit)
-- b=9(210+256t)=98+256(7+9t)
def p : Prog := ⟨2580427,3145728⟩
def y : Prog := ⟨120952,147456⟩
def target : Prog := ⟨362854,442368⟩
def x : Prog := ⟨145313,177147⟩
def leftX : Prog := ⟨27*x.a-1,27*x.d⟩

private theorem floorWt (ss : List AutoRank.Sector) (x : Nat) : 1≤AutoRank.wt ss x := by
  induction ss with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem price (w n : Nat) (h : y.at n ≤ m w) : NewDown (a+ad*w) (p.at n) := by
  have high : AutoRank.high weights522 p.a p.d=1 := by decide +kernel
  have hj : AutoRank.wt weights522 (p.at n) ≤ 1 :=
    Nat.le_trans (AutoRank.upper weights522 p.a p.d n) (Nat.le_of_eq high)
  have low := Nat.mul_le_mul_right (2*(a+ad*w)+1) (floorWt weights522 (a+ad*w))
  have hi := Nat.mul_le_mul_right (2*p.at n+1) hj
  have big : 1000*(m w+8)<a+ad*w := by unfold a ad m; omega
  have small : 3*p.at n ≤ 64*(y.at n+8) := by dsimp [p,y,Prog.at]; omega
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at low hi
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 low))
  clear low hi high hj
  omega



theorem terminal {z : Nat} (hz : 0<z) (g : Q z) :
    Converges (27*z-1) → Converges z := by
  have a := shift_meet ⟨26,27⟩ 0 ⟨11,12⟩ 2 (by decide +kernel) (z-1)
  have b := shift_meet ⟨4,4⟩ 2 ⟨1,1⟩ 0 (by decide +kernel) (z-1)
  dsimp only [Prog.at] at a b
  rw [show 26+27*(z-1)=27*z-1 by omega,show 11+12*(z-1)=3*(4*z)-1 by omega] at a
  rw [show 4+4*(z-1)=4*z by omega,show 1+1*(z-1)=z by omega] at b
  exact fun h => b (g.mp (a h))

theorem link (w n : Nat) (h : y.at n ≤ m w) (g : Q (x.at n))
    (get : Get (a+ad*w)) : Converges (y.at n) → Converges (3*y.at n-2) := by
  have j : Transfer (p.at n) := ShadowHeights.pay (by decide +kernel) (price w n h)
    (by dsimp [p,Prog.at]; omega) (by decide +kernel) get
  have e := shift_meet y 6 (xp p) 12 (by decide +kernel) n
  have f := shift_meet (yp p) 20 leftX 0 (by decide +kernel) n
  have r := shift_meet x 0 target 14 (by decide +kernel) n
  rw [xp_at] at e
  rw [yp_at,show leftX.at n=27*x.at n-1 by dsimp [leftX,x,Prog.at]; omega] at f
  rw [show 3*y.at n-2=target.at n by dsimp [target,y,Prog.at]; omega]
  exact fun v => r (terminal (by dsimp [x,Prog.at]; omega) g (f (j (e v))))

def Valid (z : Nat) :=
  (∃ b xs, MergeK16.Derives b xs z) ∨ (∃ bs, run initial bs=hit ∧ Tracks initial z (27*z-1) bs)
def Data (w H B t : Nat) := m w=1+4^H*B ∧ 1+3^H*B=y.at t
def Domain (w H B t : Nat) := Data w H B t ∧ Valid (x.at t)
def Guard (w : Nat) := ∃ H B t, Domain w H B t
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem bridge {w H B t : Nat} (d : Data w H B t) (h : Q (x.at t))
    (get : Get (a+ad*w)) : Converges (m w) → Converges (3*m w-2) := by
  obtain ⟨e,eq⟩ := d
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [eq]
  exact link w t (by rw [← eq,e]; exact Nat.add_le_add_left le 1) h get

theorem transfer {w : Nat} (g : Guard w) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨H,B,t,d,ok⟩ := g
  apply Rest28Triple.route w _ get
  apply bridge d _ get
  rcases ok with ⟨_,_,p⟩|⟨_,p,tr⟩
  · exact MergeK16.sound p
  · exact QAutomaton.sound (by dsimp [x,Prog.at]; omega) tr p

theorem fresh (w : Nat) : LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) :=
  Rest28Mixed.fresh w

private theorem oddmul {x y : Nat} (hx : x%2=1) (hy : y%2=1) : x*y%2=1 := by
  rw [Nat.mul_mod,hx,hy]
private theorem odd3 (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact oddmul ih (by decide)

-- Lift a linear congruence by one bit, preserving a nonnegative quotient.
private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩ := ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega,hv]
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]

private theorem line {A D r m x v : Nat} (e : A+D*x=r+m*v) (s : Nat) :
    A+D*(x+m*s)=r+m*(v+D*s) := by
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add m v, Nat.add_assoc]
  congr 1
  ac_rfl


private theorem cancel (H B : Nat) (h : 9 ∣ 4^H*B) : 9 ∣ B := by
  induction H with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using h
  | succ H ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    apply ih
    omega


private theorem yline (v l z : Nat) (eq : v+1+l=13440+2^14*z) :
    1+(9*v+9*l)=y.at z := by dsimp only [y,Prog.at]; omega

theorem baseLine (H : Nat) :
    ∃ w₀ t L : Nat, L%2=1 ∧ ∀ u : Nat, ∃ B, m (w₀+4^H*2^14*u)=1+4^H*B ∧
       1+3^H*B=y.at (t+L*u) := by
  let D : Nat := 19383245667680019896796723
  obtain ⟨x,b,E⟩ := solve 16334580866182086835901665 D 1 (2*H) (by decide +kernel)
  rw [Nat.pow_mul] at E
  change 16334580866182086835901665+D*x=1+4^H*b at E
  have hb : 9 ∣ b := cancel H b (by unfold D at E; omega)
  obtain ⟨b₀,rfl⟩ := hb
  let D₀ := 2153693963075557766310747
  let L := 3^H*D₀
  have hl : L%2=1 := oddmul (odd3 H) (by decide +kernel)
  obtain ⟨v,t,ev⟩ := solve (3^H*b₀+1) L (13440) 14 hl
  refine ⟨x+4^H*v,t,L,hl,?_⟩
  intro u
  let j := v+2^14*u
  refine ⟨9*b₀+D*j,?_,?_⟩
  · rw [show x+4^H*v+4^H*2^14*u=x+4^H*j by
          unfold j
          rw [Nat.mul_add (4^H) v,Nat.add_assoc,Nat.mul_assoc (4^H) (2^14)]]
    exact line E j
  · have eq : 3^H*b₀+1+L*j=13440+2^14*(t+L*u) := line ev u
    rw [Nat.mul_add (3^H),show 3^H*(9*b₀)=9*(3^H*b₀) by ac_rfl,
      show 3^H*(D*j)=9*(L*j) by unfold L; rw [show D=9*D₀ by decide]; ac_rfl]
    exact yline _ _ _ eq


theorem liftClass (H r k : Nat) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B t z, Data (w₀+4^H*2^14*2^k*u) H B t ∧
        x.at t=r+2^k*z := by
  obtain ⟨w,t,L,hl,base⟩ := baseLine H
  have h : x.d*L%2=1 := by rw [Nat.mul_mod,hl,show x.d%2=1 by decide]
  obtain ⟨i,v,e⟩ := solve (x.at t) (x.d*L) r k h
  refine ⟨w+4^H*2^14*i,?_⟩
  intro u
  obtain ⟨B,h1,h2⟩ := base (i+2^k*u)
  rw [Nat.add_assoc w, Nat.mul_assoc (4^H*2^14) (2^k),← Nat.mul_add]
  refine ⟨B,_,v+x.d*L*u,⟨h1,h2⟩,?_⟩
  rw [show x.at (t+L*(i+2^k*u))=x.at t+x.d*L*(i+2^k*u) by
        unfold Prog.at; rw [Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]]
  exact line e u

def Realized (w : Nat) := Guard w ∧ LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
      (Get (a+ad*w) → Transfer (a+ad*w))

theorem realizes {w : Nat} (g : Guard w) : Realized w :=
  ⟨g,(fresh w).1,(fresh w).2,transfer g⟩

theorem grammar (H : Nat) (b : MergeK16.Base) (xs : List MixedK16.Move) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*2^14*MergeK16.stride b xs*u;
      Realized w ∧ ∃ B t, Data w H B t ∧ MergeK16.Derives b xs (x.at t) := by
  obtain ⟨r,_,dr⟩ := MergeK16.progression b xs
  obtain ⟨w₀,pw⟩ := liftClass H r (MergeK16.lengthBits b xs)
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,t,z,d,e⟩ := pw u
  have dh : MergeK16.Derives b xs (x.at t) := by rw [e]; exact dr z
  exact ⟨realizes ⟨H,B,t,d,Or.inl ⟨b,xs,dh⟩⟩,B,t,d,dh⟩

theorem automaton (H : Nat) {bs : List Bool} (ok : run initial bs=hit) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*2^14*2^bs.length*u;
      Realized w ∧ ∃ B t, Data w H B t ∧ Tracks initial (x.at t) (27*x.at t-1) bs := by
  obtain ⟨r,_,dr⟩ := QAutomaton.cylinder bs initial 1 1 26 27 (by decide) (by decide)
  obtain ⟨w₀,pw⟩ := liftClass H (1+r) bs.length
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,t,z,d,e⟩ := pw u
  have tr := (dr (r+2^bs.length*z)).mpr ⟨z,rfl⟩
  rw [show 1+1*(r+2^bs.length*z)=x.at t by omega,
      show 26+27*(r+2^bs.length*z)=27*x.at t-1 by omega] at tr
  exact ⟨realizes ⟨H,B,t,d,Or.inr ⟨bs,ok,tr⟩⟩,B,t,d,tr⟩

end ShadowLow
