import K2Mer300
import Mer295

namespace Mer302
open TerrasClock (orbit orbit_add oddCount oddCount_add)
open Mer273 (I J high q highHit highBook yContact)
open Mer273.Rest (F win)
open Mer295 (Q V aux returns target trace18 guardOff small win63)
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted (X Y Converges Transfer converges_shift)
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1500

def t0 : Nat := 392651391
def s0 : Nat := 31251696465272756866765403253798879135956862088410006277350367032170517925711915452564224392564335740259796146836137653695557300650576150981040
def t (n : Nat) := t0+2^29*n
def s (n : Nat) := s0+2^11*(3^292*n)
def b (n : Nat) := aux (s n)
def i (n : Nat) := I (high (t n))
def j (n : Nat) := J (high (t n))
def Retained (x : Nat) := LiveNow x ∧ ¬K2Mer300.Updated x

theorem seed : q t0=Q s0 := by decide +kernel

theorem line (n : Nat) : q (t n)=Q (s n) := by
  have e : Mer273.q0+3^292*t0=212302+2^18*s0 := seed
  unfold t q Q s
  rw [Nat.mul_add (3^292),←Nat.add_assoc,e,
    Nat.mul_left_comm (3^292) (2^29),Nat.mul_add (2^18),←Nat.add_assoc,
    ←Nat.mul_assoc (2^18) (2^11),←Nat.pow_add]

theorem phases (n : Nat) :
    t n%2^29=392651391 ∧ t n%4096=639 ∧ s n%2048=432 ∧
    b n%2048=1137 ∧ b n%81=48 ∧ V (s n)%81=65 := by
  have ht : t n%2^29=392651391 := by
    unfold t
    rw [Nat.add_mul_mod_self_left]
    decide +kernel
  have hs : s n%2048=432 := by
    unfold s
    rw [show (2:Nat)^11=2048 by decide,Nat.add_mul_mod_self_left]
    decide +kernel
  refine ⟨ht,by omega,hs,?_⟩
  unfold b aux V
  omega

theorem off1494 (n : Nat) : t n%2048 ≠ 1494 := by
  have h := (phases n).2.1
  omega

theorem size (n : Nat) : 2^100 ≤ b n := by
  unfold b s aux
  rw [Nat.mul_add,←Nat.add_assoc]
  exact Nat.le_trans (by decide +kernel : 2^100 ≤ 5313+6561*s0) (Nat.le_add_right _ _)

/-- La fase de b caracteriza exactamente la selección dentro de esta rama de retorno. -/
theorem selector {w z : Nat} (e : q w=Q z) :
    aux z%2048=1137 ↔ w%2^29=t0 := by
  constructor
  · intro ph
    have H : Nat.ModEq (2^11) (aux z) (aux s0) :=
      ph.trans (by decide +kernel : 1137=aux s0%2048)
    unfold aux at H
    have Z := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime (2^11) 6561)
      (Nat.ModEq.add_left_cancel' 5313 H)
    have M : Nat.ModEq (2^29) (q w) (q t0) := by
      rw [e,seed,show (2:Nat)^29=2^18*2^11 by decide +kernel]
      exact (Z.mul_left' (2^18)).add_left 212302
    unfold q at M
    have W := Nat.ModEq.cancel_left_of_coprime
      (by decide +kernel : Nat.Coprime (2^29) (3^292))
      (Nat.ModEq.add_left_cancel' Mer273.q0 M)
    exact (show w%2^29=t0%2^29 from W).trans (by decide +kernel)
  · intro ph
    let n := w/2^29
    have form : t n=w := by
      unfold t n
      rw [←ph,Nat.mod_add_div]
    have same : Q z=Q (s n) := by rw [←e,←line,form]
    have zz : z=s n := Nat.eq_of_mul_eq_mul_left (by decide : 0<2^18)
      (Nat.add_left_cancel same)
    rw [zz]
    exact (phases n).2.2.2.1

def oldN : Nat := 735186570653953181933225130856705695072367916694460

/-- La clase anterior ocupa exactamente un residuo de n, con 169 bits adicionales. -/
theorem overlap (n : Nat) : 2^180 ∣ 9*b n+7 ↔ n%2^169=oldN := by
  change 2^180 ∣ 9*aux (s n)+7 ↔ _
  rw [Mer295.selector (line n)]
  have decomp : t n=t (n%2^169)+2^198*(n/2^169) := by
    unfold t
    rw [show (2:Nat)^198=2^29*2^169 by decide +kernel,
      Nat.mul_assoc (2^29) (2^169),Nat.add_assoc,←Nat.mul_add,Nat.mod_add_div]
  have lt : t (n%2^169)<2^198 := by
    have r := Nat.mod_lt n (by decide +kernel : 0<2^169)
    unfold t t0
    omega
  rw [decomp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
      show Mer295.t0=t oldN by decide +kernel]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2^29) (Nat.add_left_cancel h)
  · intro h
    rw [h]

theorem containsOld (k : Nat) : i (oldN+2^169*k)=Mer295.i k := by
  have eq : t (oldN+2^169*k)=Mer295.t k := by
    unfold t t0 oldN Mer295.t Mer295.t0
    omega
  unfold i Mer295.i
  rw [eq]

theorem beyondOld (k m : Nat) : i (2*k+1) ≠ Mer295.i m := by
  intro eq
  have h := Mer272R.distinct
    (show Mer272R.A (t (2*k+1))=Mer272R.A (Mer295.t m) from eq)
  unfold t t0 Mer295.t Mer295.t0 at h
  omega

theorem origins : Function.Injective i := by
  intro m n e
  have same : t m=t n := Mer272R.distinct (show Mer272R.A (t m)=Mer272R.A (t n) from e)
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<2^29) (Nat.add_left_cancel same)

theorem book (n : Nat) : 9*i n+7=2^399*Q (s n) := by
  unfold i
  rw [highBook,line]

theorem xBook (n : Nat) : 3*X (i n)+1=2^399*Q (s n) ∧ oddCount (X (i n)) 399=1 := by
  refine ⟨?_,(Mer273.countsHigh (t n)).1⟩
  rw [←book]
  unfold X
  omega

theorem cut (n : Nat) :
    orbit (X (i n)) 399=Q (s n) ∧ orbit (X (j n)) 849=F (Q (s n)) := by
  unfold i j F
  rw [(highHit _).1,(highHit _).2,line]
  exact ⟨rfl,rfl⟩

theorem hit (n : Nat) :
    orbit (X (i n)) 417=X (b n) ∧ orbit (X (j n)) 867=Y (b n) ∧
    orbit (Y (j n)) 450=Y (i n) := by
  have h := returns Power261.liftOrbit (s n)
  rw [show 417=399+18 by decide,show 867=849+18 by decide,
      orbit_add _ 399,orbit_add _ 849,(cut n).1,(cut n).2]
  exact ⟨h.1.trans (target _).1,h.2.trans (target _).2,yContact _⟩

theorem counts (n : Nat) :
    oddCount (X (i n)) 417=10 ∧ oddCount (X (j n)) 867=298 := by
  have c := Mer273.countsHigh (t n)
  have cq : oddCount (Q (s n)) 18=9 :=
    (R370Cut149.liftOrbit 18 212302 (s n)).1.trans trace18.2.1
  have cf : oddCount (F (Q (s n))) 18=9 := by
    unfold Q
    rw [Mer273.Rest.Fshift,(R370Cut149.liftOrbit _ _ _).1,trace18.2.2.2]
  rw [show 417=399+18 by decide,show 867=849+18 by decide,
      oddCount_add _ 399,oddCount_add _ 849,(cut n).1,(cut n).2,cq,cf]
  unfold i j
  rw [c.1,c.2]
  exact ⟨rfl,rfl⟩

theorem height (n : Nat) : Height267.Exact (399+1) (9*i n+7) := by
  have m : Q (s n)%4=2 := by unfold Q; omega
  rw [Height267.exactMod,book,Nat.add_assoc 399 1 1,Nat.pow_add 2 399 (1+1),
      Nat.mul_mod_mul_left,show (2:Nat)^(1+1)=4 by decide,m]
  decide +kernel

theorem noPower (n m : Nat) : orbit (F (q (t n))) (1+1)≠2^m := by
  rw [line]
  exact guardOff Power261.liftOrbit _ m

theorem noGuard (n : Nat) : ¬K2Mer276.G (high (t n)) := by
  intro g
  obtain ⟨m,e⟩ := Mer273.Rest.guardClock (t:=t n) (e:=1) (height n) g
  exact noPower n m e

theorem off288 (n : Nat) : ¬Mer288.Selected (t n) := by
  unfold Mer288.Selected
  rw [(phases n).2.1]
  decide +kernel

theorem prior (n : Nat) : LiveNow (i n) ∧ ¬K2Mer291.Updated (i n) := by
  have ph := (phases n).2.1
  have old := Mer273.Rest.fresh (t:=t n) (e:=1) (by omega) (height n) (noPower n)
  refine ⟨old.1.1,?_⟩
  rintro ((prior | ⟨u,h,eq⟩ | ⟨r,v,hr,ne,eq⟩) | ⟨u,sel,eq⟩)
  · exact old.1.2 prior
  · have same := Mer272R.distinct (show Mer272R.A (t n)=Mer272R.A u from eq)
    have p := Mer272R.phase h
    rw [←same] at p
    omega
  · have same := Mer272R.distinct (show Mer272R.A (t n)=Mer272R.A (win r v) from eq)
    have p := (K2Mer285.gainWin hr ne v).1
    rw [←same] at p
    have rr : r=63 := by omega
    rw [rr,win63] at same
    omega
  · have same := Mer272R.distinct (show Mer272R.A (t n)=Mer272R.A u from eq)
    exact off288 n (same.symm ▸ sel)

theorem origin (n : Nat) : Retained (i n) := by
  refine ⟨(prior n).1,?_⟩
  rintro (p | ⟨u,ph,_,eq⟩)
  · exact (prior n).2 p
  · have same := Mer272R.distinct (show Mer272R.A (t n)=Mer272R.A u from eq)
    exact off1494 n (same.symm ▸ ph)

theorem residues (n : Nat) : i n%81=15 ∧ j n%81=42 ∧ b n%81=48 :=
  ⟨(Power263.indexAP (high (t n))).1,(Power263.indexAP (high (t n))).2.1,
    (phases n).2.2.2.2.1⟩

theorem retainedJ (n : Nat) : Retained (j n) := K2Mer300.retained (high (t n))

theorem alternative (n : Nat) :
    LiveNow (b n) ∧ ((Mer297.Meet (b n) ∧ Transfer (b n)) ∨ ¬K2Mer300.Updated (b n)) := by
  have tr := (residues n).2.2
  obtain ⟨l,h⟩ := Mer297.alternative (b n) (size n) (phases n).2.2.2.1 (by omega)
  refine ⟨l,h.elim Or.inl (fun off => Or.inr ?_)⟩
  rintro (p | a)
  · exact off p
  · have bad := K2Mer300.phase a
    omega

theorem weights (n : Nat) :
    AutoRank.wt weights522 (i n)=1 ∧ AutoRank.wt weights522 (j n)=1 ∧
    AutoRank.wt weights522 (b n)=1 := by
  have w := (K2Mer300.price (t n)).2
  exact ⟨w.1,w.2,Mer265.weight1137 (phases n).2.2.2.1⟩

theorem prices (n : Nat) : NewDown (i n) (b n) ∧ NewDown (i n) (j n) := by
  refine ⟨?_,(K2Mer300.price (t n)).1⟩
  unfold NewDown newRank AutoRank.rank
  rw [(weights n).1,(weights n).2.2,Nat.one_mul,Nat.one_mul]
  exact small _ _ (book n)

theorem route (n : Nat) (hb : Transfer (b n)) (hj : Transfer (j n)) :
    Transfer (i n) := by
  intro hx
  have h := hit n
  have cx := (converges_shift (X (i n)) 417).mpr hx
  rw [h.1] at cx
  have cy : Converges (Y (b n)) := hb cx
  rw [←h.2.1] at cy
  have jx := (converges_shift (X (j n)) 867).mp cy
  have out := (converges_shift (Y (j n)) 450).mpr (hj jx)
  rw [h.2.2] at out
  exact out

/-- Un encuentro acotado de b da contacto directo de los X con relojes independientes. -/
theorem bridge (n : Nat) (m : Mer297.Meet (b n)) :
    ∃ l k : Nat, l ≤ 360 ∧ k ≤ 360 ∧
      orbit (X (i n)) (417+l)=orbit (X (j n)) (867+k) := by
  obtain ⟨l,k,hl,hk,e⟩ := m
  refine ⟨l,k,hl,hk,?_⟩
  rw [orbit_add _ 417,orbit_add _ 867,(hit n).1,(hit n).2.1]
  exact e

theorem updatedB (n : Nat) (u : K2Mer300.Updated (b n)) :
    Mer297.Meet (b n) ∧ Transfer (b n) :=
  Or.resolve_right (alternative n).2 (fun off => off u)

theorem ready (n : Nat) :
    Retained (i n) ∧ Retained (j n) ∧ LiveNow (b n) ∧
    ((Mer297.Meet (b n) ∧ Transfer (b n)) ∨ ¬K2Mer300.Updated (b n)) ∧
    NewDown (i n) (b n) ∧ NewDown (i n) (j n) ∧
    (Transfer (b n) → Transfer (j n) → Transfer (i n)) :=
  ⟨origin n,retainedJ n,(alternative n).1,(alternative n).2,(prices n).1,(prices n).2,route n⟩

/-- Sólo se piden fuentes retenidas más baratas en fase distinta del origen. -/
theorem payDown (n : Nat)
    (src : ∀ x, LiveNow x → ¬K2Mer300.Updated x → x%81≠15 → NewDown (i n) x → Transfer x) :
    Transfer (i n) := by
  have a := alternative n
  have h := retainedJ n
  apply route n
  · exact a.2.elim (fun d => d.2) (fun off =>
      src _ a.1 off (by rw [(residues n).2.2]; decide) (prices n).1)
  · exact src _ h.1 h.2 (by rw [(residues n).2.1]; decide) (prices n).2

theorem pay (n : Nat)
    (src : ∀ x, LiveNow x → ¬K2Mer300.Updated x → x%81≠15 → Transfer x) :
    Transfer (i n) :=
  payDown n (fun x l off ne _ => src x l off ne)

end Mer302
