import LastTrim
namespace Q19Select
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Rest28Triple (Get)
open Q19Second (org u x z target highZ)
open P53Balance (NewDown weights522)
open Q19Point (GoodPoint pt)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Rule where
  src : Prog
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  cap : Nat

def one : Rule := ⟨⟨439303791438557008695889353092762067,540681589078540185884163548994543384⟩,1,4,18,15,567⟩
def two : Rule := ⟨⟨4685907108677941426089486432989462059,5767270283504428649431077855941796096⟩,10,18,26,18,212⟩
def three : Rule := ⟨⟨1171476777169485356522371608247365513,1441817570876107162357769463985449024⟩,1,7,20,14,567⟩

theorem identities (t : Nat) :
    81*one.src.at t+77=8*z.at t ∧ 243*two.src.at t=256*z.at t+209 ∧
    243*three.src.at t+373=64*z.at t := by
  dsimp [one,two,three,z,Prog.at]; omega

def Pass (r : Rule) (t : Nat) :=
  t%2=0 ∧ GoodPoint (r.src.at t) ∧ r.src.at t%2048≠167 ∧ r.src.at t%2048≠1021 ∧
  AutoRank.wt weights522 (r.src.at t) ≤ r.cap ∧
  orbit (z.at t) r.a = orbit (X (r.src.at t)) r.b ∧
  orbit (Y (r.src.at t)) r.c = orbit (highZ.at t) r.d
instance (r : Rule) (t : Nat) : Decidable (Pass r t) := by unfold Pass; infer_instance
def Guard (t : Nat) := Pass one t ∨ Pass two t ∨ Pass three t
instance (t : Nat) : Decidable (Guard t) := by unfold Guard; infer_instance

theorem price {r : Rule} (sel : r=one ∨ r=two ∨ r=three) (t : Nat)
    (wt : AutoRank.wt weights522 (r.src.at t) ≤ r.cap) : NewDown (org t) (r.src.at t) := by
  have lo := Nat.mul_le_mul_right (2*org t+1)
    (show 1 ≤ AutoRank.wt weights522 (org t) from AutoRank.baseBound _ _)
  have hi := Nat.mul_le_mul_right (2*r.src.at t+1) wt
  unfold NewDown P53Balance.newRank AutoRank.rank
  rw [Nat.one_mul] at lo
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  clear lo hi wt
  rcases sel with rfl|rfl|rfl <;>
    dsimp [one,two,three,org,u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad,Prog.at] <;> omega

theorem useRule {r : Rule} (sel : r=one ∨ r=two ∨ r=three) (t : Nat)
    (p : Pass r t) (g : Get (org t)) : Transfer (org t) := by
  obtain ⟨_,⟨ok,sep,gate,_⟩,a,b,wt,left,right⟩ := p
  have down := price sel t wt
  have leaf : Transfer (r.src.at t) := by
    have e : (pt (r.src.at t)).at 0 = r.src.at t := by simp [pt,Prog.at]
    rw [← e] at down a b ⊢
    exact Q19Exact.payExact (p:=pt (r.src.at t)) (w:=0) ok sep down ⟨a,b⟩ gate g
  apply Q19Last.transfer_of_bridge t g
  intro start
  have h := shift_meet x 2 z 0 (by decide +kernel) t start
  have i := (converges_shift _ r.a).mpr h
  rw [left] at i
  have j := (converges_shift _ r.c).mpr (leaf ((converges_shift _ r.b).mp i))
  rw [right] at j
  exact shift_meet highZ 0 target 2 (by decide +kernel) t ((converges_shift _ r.d).mp j)

theorem transfer (t : Nat) (p : Guard t) (g : Get (org t)) : Transfer (org t) := by
  rcases p with h|h|h
  · exact useRule (Or.inl rfl) t h g
  · exact useRule (Or.inr (Or.inl rfl)) t h g
  · exact useRule (Or.inr (Or.inr rfl)) t h g

theorem result (t : Nat) (p : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t p⟩

def cut (p : Prog) (a d : Nat) : Prog := ⟨p.at a,p.d*d⟩
theorem cutAt (p : Prog) (a d v : Nat) : (cut p a d).at v=p.at (a+d*v) := by
  simp only [cut,Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem cylinder (r : Rule) (a d v : Nat)
    (even : a%2=0 ∧ d%2=0)
    (clear : Q19Point.congested (cut r.src a d)=[])
    (pos : 0<(cut r.src a d).a)
    (phase : (cut r.src a d).d%2048=0 ∧ (cut r.src a d).a%2048≠167 ∧ (cut r.src a d).a%2048≠1021)
    (bound : AutoRank.high weights522 (cut r.src a d).a (cut r.src a d).d ≤ min 567 r.cap)
    (l : meet (cut z a d) r.a (xp (cut r.src a d)) r.b=true)
    (h : meet (yp (cut r.src a d)) r.c (cut highZ a d) r.d=true) : Pass r (a+d*v) := by
  have L := meet_sound _ _ _ _ l v
  have R := meet_sound _ _ _ _ h v
  rw [xp_at] at L
  rw [yp_at] at R
  unfold Pass
  rw [← cutAt z,← cutAt r.src,← cutAt highZ]
  have wt := Nat.le_trans (AutoRank.upper weights522 _ _ v) bound
  have ph : (cut r.src a d).at v%2048=(cut r.src a d).a%2048 := by
    rw [Prog.at,Nat.add_mod,Nat.mul_mod,phase.1]; simp
  refine ⟨by rw [Nat.add_mod,Nat.mul_mod,even.1,even.2];simp,
    (Q19Point.decoder _ _).mpr ⟨?_,?_,Nat.le_trans wt (Nat.min_le_left _ _)⟩,
    by rw [ph];exact phase.2.1,by rw [ph];exact phase.2.2,Nat.le_trans wt (Nat.min_le_right _ _),L,R⟩
  · exact Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
  · rw [clear];rfl

def Outside (t : Nat) := ¬Q19Last.Last t ∧ ¬LastTrim.Guard t
theorem outside {t : Nat} (e : t%32=0) : Outside t := by
  unfold Outside Q19Last.Last LastTrim.Guard
  constructor
  · rintro (⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩) <;> omega
  · rintro ⟨v,rfl⟩;omega

theorem witness11936 (v : Nat) : Pass one (11936+32768*v) ∧ Outside (11936+32768*v) := by
  refine ⟨?_,outside (by omega)⟩
  apply cylinder <;> decide +kernel

theorem witness8992 (v : Nat) : Pass two (8992+262144*v) ∧ Outside (8992+262144*v) := by
  refine ⟨?_,outside (by omega)⟩
  apply cylinder <;> decide +kernel

theorem witness4544 (v : Nat) : Pass three (4544+16384*v) ∧ Outside (4544+16384*v) := by
  refine ⟨?_,outside (by omega)⟩
  apply cylinder <;> decide +kernel
end Q19Select
