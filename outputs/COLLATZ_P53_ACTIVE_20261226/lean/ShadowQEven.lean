import ShadowQOdd
import K16Iff
namespace ShadowQEven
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



open ShadowSister (p y target q leftQ price)
open QAutomaton (Tracks run hit)
def start : QAutomaton.State := ⟨2,2⟩
def Accept (bs : List Bool) := run start (false::bs)=hit
def Path (bs : List Bool) (x : Nat) := Tracks start x (9*x+2) (false::bs)

theorem even {bs : List Bool} {x : Nat} (h : Path bs x) : x%2=0 := by
  unfold Path at h
  rw [Tracks] at h
  exact h.1

theorem terminal {bs : List Bool} {x : Nat} (ok : Accept bs) (track : Path bs x) :
    Converges (9*x+2) ↔ Converges x := by
  have rel : QAutomaton.Rel start x (9*x+2) := by
    change ((9*x+2 : Nat) : Int)=9*(x:Int)+2
    omega
  have eq := QAutomaton.meet rel track ok
  exact (converges_shift (9*x+2) (false::bs).length).symm.trans
    ((iff_of_eq (congrArg Converges eq.symm)).trans (converges_shift x (false::bs).length))

def testTail : List Bool := [false,false,true,false,false,true,false,true,true,false,true]
theorem control : Accept testTail ∧ Path testTail 1896 := by
  constructor
  · unfold Accept; decide +kernel
  · unfold Path testTail
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_pos (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    exact True.intro

def Valid (x : Nat) := ∃ bs, Accept bs ∧ Path bs x
theorem link (w n : Nat) (h : y.at n ≤ m w) (g : Valid (q.at n))
    (get : Get (a+ad*w)) : Converges (y.at n) → Converges (3*y.at n-2) := by
  have j : Transfer (p.at n) := ShadowHeights.pay (by decide +kernel) (price w n h)
    (by dsimp [p,Prog.at]; omega) (by decide +kernel) get
  have e := shift_meet y 6 (xp p) 12 (by decide +kernel) n
  have f := shift_meet (yp p) 44 leftQ 0 (by decide +kernel) n
  have r := shift_meet q 0 target 38 (by decide +kernel) n
  rw [xp_at] at e
  rw [yp_at,show leftQ.at n=9*q.at n+2 by dsimp [leftQ,q,Prog.at]; omega] at f
  rw [show 3*y.at n-2=target.at n by dsimp [target,y,Prog.at]; omega]
  obtain ⟨bs,ok,path⟩ := g
  exact fun v => r ((terminal ok path).mp (f (j (e v))))

def Domain (w H B t : Nat) : Prop :=
  m w=1+4^H*B ∧ 1+3^H*B=y.at t ∧ Valid (q.at t)
def Guard (w : Nat) := ∃ H B t, Domain w H B t
def Extra (i : Nat) := ∃ w, Guard w ∧ i=a+ad*w

theorem transfer {w : Nat} (g : Guard w) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨H,B,t,e,eq,gq⟩ := g
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  apply Rest28Triple.route w _ get
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [eq]
  exact link w t (by rw [← eq,e]; exact Nat.add_le_add_left le 1) gq get

theorem apart {w : Nat} (g : Guard w) {J K C : Nat} (hk : 30≤K)
    (old : ShadowHeights.Domain w J K C) : False := by
  obtain ⟨H,B,t,e,eq,_⟩ := g
  obtain ⟨f,bit⟩ := old
  obtain ⟨v,hv⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 38≤K+8 by omega)) bit
  dsimp only [y,Prog.at] at eq
  have st := (Rest28Odd.anchors (s:=154618822655+309237645312*t) (t:=34359738368*v-1)
    e (by omega) (by omega) f (by omega) (by omega)).2.2
  omega

theorem previous {i : Nat} (g : Extra i) : ¬ShadowHeights.Extra i ∧ ¬ShadowPort.Extra i := by
  obtain ⟨w,h,rfl⟩ := g
  constructor
  · rintro ⟨v,⟨J,K,C,_,hk,d⟩,eq⟩
    have ew : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq)
    subst v
    exact apart h hk d
  · rintro ⟨u,eq⟩
    have ew : w=ShadowPort.W u := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq)
    rw [ew] at h
    apply apart (J:=0) (K:=30) (C:=m (ShadowPort.W u)-1) h (by decide)
    have z := ShadowPort.corridor u
    have pos : 0<m (ShadowPort.W u) := by unfold m; omega
    unfold ShadowHeights.Domain
    simp only [Nat.pow_zero,Nat.one_mul]
    exact ⟨by omega,Nat.dvd_of_mod_eq_zero (by rw [show m (ShadowPort.W u)-1+9=m (ShadowPort.W u)+8 by omega]; exact z)⟩



private theorem same {w H B t J D v : Nat}
    (e : m w=1+4^H*B) (eq : 1+3^H*B=y.at t)
    (f : m w=1+4^J*D) (ef : 1+3^J*D=y.at v) : t=v := by
  dsimp only [y,Prog.at] at eq ef
  have st := (Rest28Odd.anchors (s:=154618822655+309237645312*t)
    (t:=154618822655+309237645312*v) e (by omega) (by omega) f (by omega) (by omega)).2.2
  omega

theorem separate {w : Nat} (g : Guard w) : ¬ShadowQOdd.Guard w := by
  obtain ⟨H,B,t,e,eq,bs,_,track⟩ := g
  rintro ⟨J,D,v,f,ef,_,_,tr⟩
  have tv := same e eq f ef
  have ho := ShadowQOdd.odd tr
  rw [← tv] at ho
  have := even track
  omega

theorem disjoint {i : Nat} (g : Extra i) :
    ¬ShadowQOdd.Extra i ∧ ¬ShadowHeights.Extra i ∧ ¬ShadowPort.Extra i := by
  refine ⟨?_,previous g⟩
  obtain ⟨w,h,rfl⟩ := g
  rintro ⟨v,hv,eq⟩
  have ew : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq)
  exact separate h (ew.symm ▸ hv)

-- Keep the full Extra for set subtraction, including q = 2 mod 4.
theorem overlap {w H B t : Nat} (h : Domain w H B t) :
    ShadowSister.Guard w ↔ ReverseQ64.GoodQ (q.at t) := by
  constructor
  · rintro ⟨J,D,v,f,ef,g⟩
    rw [same h.1 h.2.1 f ef]
    exact g
  · exact fun g => ⟨H,B,t,h.1,h.2.1,g⟩

theorem zeroFour {w H B t : Nat} (h : Domain w H B t) (hz : q.at t%4=0) :
    ¬ShadowSister.Extra (a+ad*w) := by
  rintro ⟨v,g,eq⟩
  have ew : w=v := Nat.eq_of_mul_eq_mul_left (by unfold ad; decide) (Nat.add_left_cancel eq)
  subst v
  obtain ⟨_,_,_,e,_⟩ := (overlap h).mp g
  omega

theorem line (bs : List Bool) (t L : Nat) (hl : L%2=1) :
    ∃ r : Nat, r<2^(false::bs).length ∧ ∀ u,
      Path bs (q.at (t+L*u)) ↔ ∃ k : Nat, u=r+2^(false::bs).length*k := by
  have h : q.d*L%2=1 := by rw [Nat.mul_mod,hl,show q.d%2=1 by decide]
  have h' : 9*(q.d*L)%2=1 := by omega
  obtain ⟨r,hr,c⟩ := QAutomaton.cylinder (false::bs) start (q.at t) (q.d*L)
    (9*q.at t+2) (9*(q.d*L)) h h'
  refine ⟨r,hr,?_⟩
  intro u
  have eq : q.at (t+L*u)=q.at t+q.d*L*u := by
    unfold Prog.at
    rw [Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]
  unfold Path
  rw [eq,show 9*(q.at t+q.d*L*u)+2=9*q.at t+2+9*(q.d*L)*u by
    rw [Nat.mul_assoc 9 (q.d*L)]; omega]
  exact c u

theorem crt (H : Nat) {bs : List Bool} (ok : Accept bs) :
    ∃ w₀ : Nat, ∀ u : Nat, ∃ B t, Domain (w₀+4^H*2^38*2^(false::bs).length*u) H B t ∧
      Path bs (q.at t) := by
  obtain ⟨w,t,L,hl,base⟩ := ShadowSister.baseLine H
  obtain ⟨x,_,sx⟩ := line bs t L hl
  refine ⟨w+4^H*2^38*x,?_⟩
  intro u
  obtain ⟨B,e,eq⟩ := base (x+2^(false::bs).length*u)
  have path := (sx (x+2^(false::bs).length*u)).mpr ⟨u,rfl⟩
  rw [Nat.add_assoc w, Nat.mul_assoc (4^H*2^38) (2^(false::bs).length),← Nat.mul_add]
  exact ⟨B,_,⟨e,eq,bs,ok,path⟩,path⟩

theorem allWords (H : Nat) {bs : List Bool} (ok : Accept bs) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*2^38*2^(false::bs).length*u;
      (∃ B t, Domain w H B t ∧ Path bs (q.at t)) ∧ LiveNow (a+ad*w) ∧
      ¬K17FirstTwo.Candidate (a+ad*w) ∧ (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨w₀,pw⟩ := crt H ok
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,t,h,sel⟩ := pw u
  have f := Rest28Mixed.fresh (w₀+4^H*2^38*2^(false::bs).length*u)
  exact ⟨⟨B,t,h,sel⟩,f.1,f.2,transfer ⟨H,B,t,h⟩⟩

end ShadowQEven
