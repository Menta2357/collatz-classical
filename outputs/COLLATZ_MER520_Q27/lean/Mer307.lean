import K2Mer304

namespace Mer307
open TerrasClock (orbit orbit_add oddCount oddCount_add)
open Mer273 (I J high q highHit highBook yContact)
open Mer273.Rest (F Fshift win row start)
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted (X Y Converges Transfer converges_shift)
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1500

inductive Row where
  | k7 | k8 | k9 | k10 | k11
  deriving DecidableEq

def k : Row → Nat
  | .k7 => 7
  | .k8 => 8
  | .k9 => 9
  | .k10 => 10
  | .k11 => 11
def a : Row → Nat
  | .k7 => 94
  | .k8 => 246
  | .k9 => 382
  | .k10 => 706
  | .k11 => 1305
def c : Row → Nat
  | .k7 => 20
  | .k8 => 26
  | .k9 => 182
  | .k10 => 56
  | .k11 => 155
def d : Row → Nat
  | .k7 => 27
  | .k8 => 27
  | .k9 => 243
  | .k10 => 81
  | .k11 => 243
def t0 : Row → Nat
  | .k7 => 1040537871
  | .k8 => 38155431
  | .k9 => 1044583855
  | .k10 => 7423975859
  | .k11 => 14557596250
def x : Row → Nat
  | .k7 => 141534
  | .k8 => 516086
  | .k9 => 1927038
  | .k10 => 843458
  | .k11 => 6776089
def v0 : Row → Nat
  | .k7 => 15941
  | .k8 => 29063
  | .k9 => 488333
  | .k10 => 35624
  | .k11 => 429284
def r : Row → Nat
  | .k7 => 10
  | .k8 => 10
  | .k9 => 12
  | .k10 => 11
  | .k11 => 12
def e : Row → Nat
  | .k7 => 1
  | .k8 => 1
  | .k9 => 1
  | .k10 => 1
  | .k11 => 0
def g : Row → Nat
  | .k7 => 2
  | .k8 => 1
  | .k9 => 2
  | .k10 => 0
  | .k11 => 0

def D (p : Row) := k p+12
def t (p : Row) (n : Nat) := t0 p + 2^(D p+11)*n
def s0 (p : Row) := (q (t0 p)-x p)/2^D p
def s (p : Row) (n : Nat) := s0 p+2^11*(3^292*n)
def u0 (p : Row) := (x p-a p)/2^k p
def u (p : Row) (n : Nat) := u0 p+2^12*s p n
def z (p : Row) (n : Nat) := c p+d p*u p n
def y0 (p : Row) := (c p+d p*u0 p-1183)/4096
def y (p : Row) (n : Nat) := y0 p+d p*s p n
def v (p : Row) (n : Nat) := v0 p+3^r p*s p n
def b (p : Row) (n : Nat) := (v p n-2)/3
def i (p : Row) (n : Nat) := I (high (t p n))
def j (p : Row) (n : Nat) := J (high (t p n))
def Retained (w : Nat) := LiveNow w ∧ ¬K2Mer304.Updated w

theorem seed (p : Row) :
    t0 p < 2^(D p+11) ∧ q (t0 p)=x p+2^D p*s0 p ∧ 0 < s0 p := by
  cases p <;> decide +kernel

theorem line (p : Row) (n : Nat) :
    q (t p n)=x p+2^D p*s p n := by
  have E : Mer273.q0+3^292*t0 p=x p+2^D p*s0 p := (seed p).2.1
  unfold t q s
  rw [Nat.mul_add (3^292),←Nat.add_assoc,E,
    Nat.mul_left_comm (3^292) (2^(D p+11)),Nat.mul_add (2^D p),←Nat.add_assoc,
    ←Nat.mul_assoc (2^D p) (2^11),←Nat.pow_add]

theorem input (p : Row) (n : Nat) :
    q (t p n)=a p+2^k p*u p n := by
  have h : x p=a p+2^k p*u0 p := by cases p <;> decide +kernel
  rw [line,h]
  unfold u D
  rw [Nat.pow_add,Nat.mul_assoc,Nat.add_assoc,←Nat.mul_add]

theorem key (p : Row) (n : Nat) :
    z p n=1183+2^12*y p n ∧ v p n=632+2187*y p n := by
  have h : c p+d p*u0 p=1183+2^12*y0 p ∧
      v0 p=632+2187*y0 p ∧ 3^r p=2187*d p := by cases p <;> decide +kernel
  unfold z u y v
  rw [Nat.mul_add (d p),←Nat.add_assoc,h.1,h.2.1,h.2.2]
  constructor <;> ring

/-- El primer intercambio invierte la orientación de la pareja. -/
theorem firstSwap (p : Row) (n : Nat) :
    orbit (q (t p n)) (k p)=F (z p n) ∧
    orbit (F (q (t p n))) (k p)=z p n := by
  have h : orbit (a p) (k p)=F (c p) ∧ orbit (F (a p)) (k p)=c p ∧
      3^oddCount (a p) (k p)=9*d p ∧ 3^oddCount (F (a p)) (k p)*9=d p := by
    cases p <;> decide +kernel
  rw [input,Fshift,Power261.liftOrbit,Power261.liftOrbit,h.1,h.2.1,h.2.2.1,
      ←Nat.mul_assoc (3^oddCount (F (a p)) (k p)) 9,h.2.2.2]
  unfold z F
  constructor <;> ring

/-- A los doce pasos siguientes la orientación inicial queda restaurada. -/
theorem secondSwap (p : Row) (n : Nat) :
    orbit (F (z p n)) 12=v p n ∧ orbit (z p n) 12=F (v p n) := by
  have h : orbit (F 1183) 12=632 ∧ orbit 1183 12=F 632 ∧
      3^oddCount (F 1183) 12*9=2187 ∧ 3^oddCount 1183 12=9*2187 := by
    decide +kernel
  rw [(key p n).1,(key p n).2,Fshift,Power261.liftOrbit,Power261.liftOrbit,
      h.1,h.2.1,←Nat.mul_assoc (3^oddCount (F 1183) 12) 9,h.2.2.1,h.2.2.2]
  unfold F
  constructor <;> ring

theorem returns (p : Row) (n : Nat) :
    orbit (q (t p n)) (D p)=v p n ∧ orbit (F (q (t p n))) (D p)=F (v p n) := by
  unfold D
  rw [orbit_add _ (k p),orbit_add _ (k p),(firstSwap p n).1,(firstSwap p n).2]
  exact secondSwap p n

theorem counts (p : Row) (n : Nat) :
    oddCount (q (t p n)) (D p)=r p ∧ oddCount (F (q (t p n))) (D p)=r p := by
  rw [line,Fshift,(R370Cut149.liftOrbit _ _ _).1,(R370Cut149.liftOrbit _ _ _).1]
  cases p <;> decide +kernel

theorem value (p : Row) (n : Nat) :
    3*2^100+2 ≤ v p n ∧ v p n%2048=1365 ∧ v p n%243=146 := by
  let V := v0 p+3^r p*s0 p
  have h : 3*2^100+2 ≤ V ∧ V%2048=1365 ∧ v0 p%243=146 ∧ 243 ∣ 3^r p := by
    unfold V
    cases p <;> decide +kernel
  have val : v p n=V+2048*(3^r p*(3^292*n)) := by
    unfold v s V
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^r p) (2^11),
        show (2:Nat)^11=2048 by decide]
  refine ⟨?_,?_,?_⟩
  · rw [val]
    exact Nat.le_trans h.1 (Nat.le_add_right _ _)
  · rw [val,Nat.add_mul_mod_self_left,h.2.1]
  · unfold v
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h.2.2.2 (s p n)),
        Nat.add_zero,Nat.mod_mod,h.2.2.1]

theorem facts (p : Row) (n : Nat) :
    2^100 ≤ b p n ∧ b p n%2048=1137 ∧ b p n%81=48 ∧ v p n%81=65 := by
  obtain ⟨l,h,g'⟩ := value p n
  have eq : v p n=3*b p n+2 := by unfold b; omega
  rw [eq] at l h g'
  have M : Nat.ModEq 2048 (3*b p n+2) (3*1137+2) :=
    h.trans (by decide : 1365=(3*1137+2)%2048)
  have rem : Nat.ModEq 2048 (b p n) 1137 :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 2048 3)
      (Nat.ModEq.add_right_cancel' 2 M)
  refine ⟨by omega,rem,by omega,?_⟩
  rw [eq]
  omega

theorem target (p : Row) (n : Nat) :
    v p n=X (b p n) ∧ F (v p n)=Y (b p n) := by
  have h := (value p n).2.2
  unfold X Y b F
  omega

theorem book (p : Row) (n : Nat) :
    9*i p n+7=2^399*q (t p n) ∧ oddCount (X (i p n)) 399=1 :=
  ⟨highBook _,(Mer273.countsHigh (t p n)).1⟩

theorem hit (p : Row) (n : Nat) :
    orbit (X (i p n)) (399+D p)=X (b p n) ∧
    orbit (X (j p n)) (849+D p)=Y (b p n) ∧ orbit (Y (j p n)) 450=Y (i p n) := by
  have h := returns p n
  unfold i j
  rw [orbit_add _ 399,orbit_add _ 849,(highHit _).1,(highHit _).2]
  exact ⟨h.1.trans (target p n).1,h.2.trans (target p n).2,yContact _⟩

theorem totalCounts (p : Row) (n : Nat) :
    oddCount (X (i p n)) (399+D p)=1+r p ∧
    oddCount (X (j p n)) (849+D p)=289+r p := by
  unfold i j
  rw [oddCount_add _ 399,oddCount_add _ 849,(highHit _).1,(highHit _).2,
      (Mer273.countsHigh _).1,(Mer273.countsHigh _).2]
  exact ⟨congrArg (1+·) (counts p n).1,congrArg (289+·) (counts p n).2⟩

theorem guardData (p : Row) :
    e p+1 ≤ D p ∧ x p%2^(e p+1)=2^e p ∧
    Height267.Exact (g p) (orbit (F (x p)) (e p+1)) ∧
    orbit (F (x p)) (e p+1)%2^(D p-(e p+1)) ≠ 0 := by
  rw [Height267.exactMod]
  cases p <;> decide +kernel

theorem height (p : Row) (n : Nat) :
    Height267.Exact (399+e p) (9*i p n+7) := by
  have E : q (t p n)%2^(e p+1)=2^e p := by
    have d' : 2^(e p+1) ∣ 2^D p*s p n :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (guardData p).1) _
    rw [line,Nat.add_mod,Nat.mod_eq_zero_of_dvd d',Nat.add_zero,Nat.mod_mod,
        (guardData p).2.1]
  rw [Height267.exactMod,(book p n).1,Nat.add_assoc 399 (e p) 1,
      Nat.pow_add 2 399 (e p+1),Nat.mul_mod_mul_left,E,Nat.pow_add]

theorem noPower (p : Row) (n m : Nat) :
    orbit (F (q (t p n))) (e p+1) ≠ 2^m := by
  have pos : 0 < s p n := Nat.lt_of_lt_of_le (seed p).2.2 (Nat.le_add_right _ _)
  rw [line]
  exact Mer273.Rest.nonPower Power261.liftOrbit
    (guardData p).1 (guardData p).2.2.2 pos m

theorem noGuard (p : Row) (n : Nat) : ¬K2Mer276.G (high (t p n)) := by
  intro h
  obtain ⟨m,eq⟩ := Mer273.Rest.guardClock (t:=t p n) (e:=e p) (height p n) h
  exact noPower p n m eq

theorem modT (p : Row) (n l : Nat) (le : l ≤ D p+11) :
    t p n%2^l=t0 p%2^l := by
  have h : 2^l ∣ 2^(D p+11)*n := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 le) _
  unfold t
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.add_zero,Nat.mod_mod]

theorem lowT (p : Row) (n : Nat) : t p n%4096=t0 p%4096 :=
  modT p n 12 (by cases p <;> decide)

theorem disjoint {p p' : Row} {n m : Nat} (h : i p n=i p' m) :
    p=p' ∧ n=m := by
  have eq := Mer272R.distinct (show Mer272R.A (t p n)=Mer272R.A (t p' m) from h)
  have ph : t0 p%4096=t0 p'%4096 := by rw [←lowT p n,←lowT p' m,eq]
  have chk (l m' : Row) : t0 l%4096=t0 m'%4096 → l=m' := by
    cases l <;> cases m' <;> decide +kernel
  have same := chk p p' ph
  subst p'
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by cases p <;> decide +kernel : 0 < 2^(D p+11))
    (Nat.add_left_cancel eq)⟩

theorem exclusions (p : Row) (n : Nat) :
    t p n%64≠31 ∧ t p n%2048≠1494 ∧ t p n%4096≠639 ∧ ¬Mer288.Selected (t p n) := by
  unfold Mer288.Selected
  rw [lowT,show t p n%64=t0 p%64 from modT p n 6 (by cases p <;> decide),
    show t p n%2048=t0 p%2048 from modT p n 11 (by cases p <;> decide)]
  cases p <;> decide +kernel

theorem offWin (p : Row) (n w : Nat) : t p n ≠ win (t p n%64) w := by
  have ph : t p n%64=t0 p%64 := modT p n 6 (by cases p <;> decide)
  rw [ph]
  let R := row (t0 p%64)
  have le : R.k ≤ D p+11 := by unfold R; cases p <;> decide +kernel
  have bad : t0 p%2^R.k ≠ start R.good R.k%2^R.k := by
    unfold R
    cases p <;> decide +kernel
  intro eq
  have h := congrArg (fun z : Nat => z%2^R.k) eq
  change t p n%2^R.k=(start R.good R.k+2^R.k*w)%2^R.k at h
  rw [modT p n R.k le,Nat.add_mul_mod_self_left] at h
  exact bad h

theorem origin (p : Row) (n : Nat) : Retained (i p n) := by
  obtain ⟨h31,h1494,h639,h288⟩ := exclusions p n
  have old := Mer273.Rest.fresh (t:=t p n) (e:=e p) h31 (height p n) (noPower p n)
  have inj (w : Nat) (eq : i p n=I (high w)) : t p n=w :=
    Mer272R.distinct (show Mer272R.A (t p n)=Mer272R.A w from eq)
  refine ⟨old.1.1,?_⟩
  rintro ((((prior | ⟨w,h,eq⟩ | ⟨r',w,hr,ne,eq⟩) | ⟨w,sel,eq⟩) | ⟨w,ph,_,eq⟩) | ⟨w,eq⟩)
  · exact old.1.2 prior
  · exact h1494 ((inj w eq).symm ▸ Mer272R.phase h)
  · have same := inj _ eq
    have ph := (K2Mer285.gainWin hr ne w).1
    rw [←same] at ph
    exact offWin p n w (by rw [ph]; exact same)
  · exact h288 ((inj w eq).symm ▸ sel)
  · exact h1494 ((inj w eq).symm ▸ ph)
  · have same := inj (Mer302.t w) eq
    exact h639 (by rw [same]; exact (Mer302.phases w).2.1)

theorem residues (p : Row) (n : Nat) :
    i p n%81=15 ∧ j p n%81=42 ∧ b p n%81=48 :=
  ⟨(Power263.indexAP (high (t p n))).1,(Power263.indexAP (high (t p n))).2.1,
    (facts p n).2.2.1⟩

theorem retainedJ (p : Row) (n : Nat) : Retained (j p n) :=
  K2Mer304.retained (high (t p n))

theorem alternative (p : Row) (n : Nat) :
    LiveNow (b p n) ∧
    ((Mer297.Meet (b p n) ∧ Transfer (b p n)) ∨ ¬K2Mer304.Updated (b p n)) := by
  obtain ⟨big,ph,tr,_⟩ := facts p n
  have ne : b p n%81≠15 := by omega
  rw [K2Mer304.unchanged ne]
  obtain ⟨l,h⟩ := Mer297.alternative _ big ph (by omega)
  refine ⟨l,h.elim Or.inl (fun off => Or.inr ?_)⟩
  rintro (pr | a')
  · exact off pr
  · exact ne (K2Mer300.phase a')

theorem updatedB (p : Row) (n : Nat) (h : K2Mer304.Updated (b p n)) :
    Mer297.Meet (b p n) ∧ Transfer (b p n) :=
  Or.resolve_right (alternative p n).2 (fun off => off h)

theorem weights (p : Row) (n : Nat) :
    AutoRank.wt weights522 (i p n)=1 ∧ AutoRank.wt weights522 (j p n)=1 ∧
    AutoRank.wt weights522 (b p n)=1 := by
  have w := (K2Mer300.price (t p n)).2
  exact ⟨w.1,w.2,Mer265.weight1137 (facts p n).2.1⟩

theorem small (p : Row) (n : Nat) : 3*v p n < q (t p n) := by
  have h : 3*v0 p < x p ∧ 3*3^r p ≤ 2^D p := by cases p <;> decide +kernel
  rw [line]
  unfold v
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2)

theorem prices (p : Row) (n : Nat) : NewDown (i p n) (b p n) ∧ NewDown (i p n) (j p n) := by
  refine ⟨?_,(K2Mer300.price (t p n)).1⟩
  unfold NewDown newRank AutoRank.rank
  rw [(weights p n).1,(weights p n).2.2,Nat.one_mul,Nat.one_mul]
  have H := Nat.mul_le_mul_right (q (t p n)) (by decide : 64 ≤ (2:Nat)^399)
  rw [←(book p n).1] at H
  have h := small p n
  rw [(target p n).1] at h
  unfold X at h
  omega

theorem route (p : Row) (n : Nat) (hb : Transfer (b p n)) (hj : Transfer (j p n)) :
    Transfer (i p n) := by
  intro hx
  have h := hit p n
  have cx := (converges_shift (X (i p n)) (399+D p)).mpr hx
  rw [h.1] at cx
  have cy : Converges (Y (b p n)) := hb cx
  rw [←h.2.1] at cy
  have jx := (converges_shift (X (j p n)) (849+D p)).mp cy
  have out := (converges_shift (Y (j p n)) 450).mpr (hj jx)
  rw [h.2.2] at out
  exact out

theorem bridge (p : Row) (n : Nat) (m : Mer297.Meet (b p n)) :
    ∃ l w : Nat, l ≤ 360 ∧ w ≤ 360 ∧
      orbit (X (i p n)) (399+D p+l)=orbit (X (j p n)) (849+D p+w) := by
  obtain ⟨l,w,hl,hw,h⟩ := m
  refine ⟨l,w,hl,hw,?_⟩
  rw [orbit_add _ (399+D p),orbit_add _ (849+D p),(hit p n).1,(hit p n).2.1]
  exact h

theorem ready (p : Row) (n : Nat) :
    Retained (i p n) ∧ Retained (j p n) ∧ LiveNow (b p n) ∧
    ((Mer297.Meet (b p n) ∧ Transfer (b p n)) ∨ ¬K2Mer304.Updated (b p n)) ∧
    NewDown (i p n) (b p n) ∧ NewDown (i p n) (j p n) ∧
    (Transfer (b p n) → Transfer (j p n) → Transfer (i p n)) :=
  ⟨origin p n,retainedJ p n,(alternative p n).1,(alternative p n).2,
   (prices p n).1,(prices p n).2,route p n⟩

theorem payDown (p : Row) (n : Nat)
    (src : ∀ w, LiveNow w → ¬K2Mer304.Updated w → w%81≠15 →
       NewDown (i p n) w → Transfer w) :
    Transfer (i p n) := by
  have A := alternative p n
  have B := retainedJ p n
  apply route p n
  · exact A.2.elim (fun h => h.2) (fun off =>
      src _ A.1 off (by rw [(residues p n).2.2]; decide) (prices p n).1)
  · exact src _ B.1 B.2 (by rw [(residues p n).2.1]; decide) (prices p n).2

theorem pay (p : Row) (n : Nat)
    (src : ∀ w, LiveNow w → ¬K2Mer304.Updated w → w%81≠15 → Transfer w) :
    Transfer (i p n) :=
  payDown p n (fun w l off ne _ => src w l off ne)

end Mer307
