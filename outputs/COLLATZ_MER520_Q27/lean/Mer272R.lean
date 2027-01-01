import Mer272Mask

namespace Mer272R
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (X Y Transfer Converges)
open P53Balance (NewDown weights522 newRank)
open TerrasClock (orbit oddCount)
open Mer273 (a I J high q)

set_option maxHeartbeats 600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024

def base : Nat := 1198348086405867679186935540537583014919325724263796182
def keep (s : Nat) := base + 2^180*s
def direct (s : Nat) := Mer273.witness + 2^43*s
def Domain (t : Nat) := (∃ s, t = keep s) ∨ ∃ s, t = direct s
def A (t : Nat) := I (high t)
def B (t : Nat) := J (high t)
abbrev Prior := K2Mer262.Updated
def Added (x : Nat) := ∃ t, Domain t ∧ x = A t
def Updated (x : Nat) := Prior x ∨ Added x
def Remaining := Rest Updated

private theorem red (x d s k : Nat) (dv : k ∣ d) : (x+d*s)%k=x%k := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv s), Nat.add_zero, Nat.mod_mod]

theorem phase {t : Nat} (h : Domain t) : t%2048=1494 := by
  rcases h with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · rw [keep,red _ _ _ _ (by decide : 2048 ∣ 2^180)]
    decide +kernel
  · rw [direct,red _ _ _ _ (by decide : 2048 ∣ 2^43)]
    decide +kernel

theorem parameters_ne (s v : Nat) : keep s ≠ direct v := by
  intro e
  have E := congrArg (fun x : Nat => x%2^43) e
  change keep s %2^43 = direct v %2^43 at E
  rw [keep,direct,red _ _ _ _ (by decide : 2^43 ∣ (2:Nat)^180),
    red _ _ _ _ (dvd_refl (2^43))] at E
  exact (by decide +kernel : base%2^43 ≠ Mer273.witness%2^43) E

theorem value (t : Nat) : 9*A t+7=2^399*(3*a t+2) :=
  (Mer273.highBook t).trans (congrArg (fun x : Nat => 2^399*x) (Mer273.qForm t))

private theorem oddAux (x : Nat) (hx : x%2048=1137) : (3*x+2)%2=1 := by omega

theorem height {t : Nat} (h : Domain t) : Height267.Exact 399 (9*A t+7) := by
  have ph := (Mer273.aPhase t).2.mpr (phase h)
  rw [Height267.exactMod, value, Nat.pow_succ 2 399, Nat.mul_mod_mul_left,
    oddAux _ ph, Nat.mul_one]

theorem fresh (t : Nat) : LiveNow (A t) ∧ ¬Prior (A t) := by
  have ht := (MER262.simultaneous (high t)).1
  rw [←(K2Mer262.align (high t)).1] at ht
  refine ⟨ht.1, ?_⟩
  rintro (old | ⟨s,e⟩)
  · exact ht.2 old
  · have H := (Mer271.oldHeight s).2
    rw [←e,value] at H
    exact H (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by decide : 180+1≤399)) _)

theorem aCross (t r : Nat) : a t ≠ I r := by
  intro eq
  have h := (Mer273.aPhase t).1
  rw [eq,show I r %81=15 from (Power263.indexAP r).1] at h
  contradiction

theorem retainedB (t : Nat) : LiveNow (B t) ∧ ¬Updated (B t) := by
  have l := Mer273.jRetained (high t)
  refine ⟨l.1,?_⟩
  rintro (old | ⟨u,_,e⟩)
  · exact l.2 old
  · exact Mer271.cross81 (high t) (high u) e

theorem downB (t : Nat) : NewDown (A t) (B t) :=
  Mer265.down (Power263.ap (high t))

private theorem smallAux (x y : Nat) (e : 9*x+7=2^399*(3*y+2)) :
    4096*(2*y+1)<729*(2*x+1) := by
  have m := Nat.mul_le_mul_right (3*y+2) (by decide : 64 ≤ (2:Nat)^399)
  rw [←e] at m
  clear e
  omega

theorem downAUX {t : Nat} (h : Domain t) : NewDown (A t) (a t) := by
  have w : AutoRank.wt weights522 (A t)=1 :=
    (Mer265.weights (Power263.ap (high t))).1
  unfold NewDown newRank AutoRank.rank
  rw [w,(Mer273.aAdmitted t (phase h)).2,Nat.one_mul,Nat.one_mul]
  exact smallAux _ _ (value t)

theorem aLine (b k s : Nat) : a (b+2^k*s)=a b+2^k*(3^291*s) := by
  unfold a
  rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^291) (2^k)]

private theorem cod (x : Nat) (h : x%81=48) : x%27=21 := by omega

theorem keepFacts (s : Nat) :
    2^580 ≤ a (keep s) ∧ 2^180 ∣ 9*a (keep s)+7 ∧ a (keep s)%27=21 := by
  have tr := (Mer273.aPhase (keep s)).1
  refine ⟨?_,?_,cod _ tr⟩
  · rw [keep,aLine]
    exact Nat.le_trans (by decide +kernel : 2^580 ≤ a base) (Nat.le_add_right _ _)
  · rw [keep,aLine,Nat.mul_add,Nat.add_right_comm, Nat.mul_left_comm 9 (2^180)]
    exact dvd_add (by decide +kernel : 2^180 ∣ 9*a base+7) (dvd_mul_right _ _)

theorem retainedAUX (s : Nat) : LiveNow (a (keep s)) ∧ ¬Updated (a (keep s)) := by
  obtain ⟨big,dv,tr⟩ := keepFacts s
  have l := Mer272Mask.residual _ big dv tr
  refine ⟨l.1,?_⟩
  rintro ((old | ⟨u,e⟩) | ⟨t,_,e⟩)
  · exact l.2 old
  · exact aCross _ (Power263.r u) e
  · exact aCross _ (high t) e

theorem trace43 :
    orbit (X (a Mer273.witness)) 43 = orbit (Y (a Mer273.witness)) 43 ∧
    oddCount (X (a Mer273.witness)) 43=14 ∧ oddCount (Y (a Mer273.witness)) 43=12 := by
  decide +kernel

theorem meet43 (s : Nat) : orbit (X (a (direct s))) 43 = orbit (Y (a (direct s))) 43 := by
  have hx : X (a (direct s))=X (a Mer273.witness)+2^43*(3*(3^291*s)) := by
    rw [direct,aLine]
    unfold X
    rw [Nat.mul_add,Nat.mul_left_comm 3 (2^43),Nat.add_right_comm]
  have hy : Y (a (direct s))=Y (a Mer273.witness)+2^43*(27*(3^291*s)) := by
    rw [direct,aLine]
    unfold Y
    rw [Nat.mul_add,Nat.mul_left_comm 27 (2^43),Nat.add_right_comm]
  rw [hx,hy,Power261.liftOrbit,Power261.liftOrbit,trace43.1,trace43.2.1,trace43.2.2,
    ←Nat.mul_assoc (3^14) 3,←Nat.mul_assoc (3^12) 27,
    show (3:Nat)^14*3=3^12*27 by decide]

theorem directAux (s : Nat) : Transfer (a (direct s)) :=
  R370GlobalSync160.direct 43 _ (meet43 s)

theorem alreadyPaid (s : Nat) : LiveNow (a (direct s)) ∧ Prior (a (direct s)) := by
  have l := (Mer273.aAdmitted _ (phase (t:=direct s) (.inr ⟨s,rfl⟩))).1
  have d : R370Async360.Updated (a (direct s)) := by
    by_cases h : R370Async360.Prior (a (direct s))
    · exact .inl h
    · exact .inr ⟨l,h,43,43,by decide,by decide,meet43 s⟩
  have a1 : K2Live438.Updated (a (direct s)) := .inl (.inl d)
  have a2 : K2Delta140.Updated (a (direct s)) := .inl (.inl (.inl (.inl a1)))
  have a3 : GGComp2957.Updated (a (direct s)) := .inl (.inl (.inl (.inl a2)))
  exact ⟨l,.inl a3⟩

theorem books (t : Nat) :
    orbit (X (A t)) 399=X (a t) ∧ orbit (X (B t)) 849=Y (a t) ∧
    orbit (Y (B t)) 450=Y (A t) ∧
    oddCount (X (A t)) 399=1 ∧ oddCount (X (B t)) 849=289 :=
  ⟨(Mer273.viaA t).1,(Mer273.viaA t).2,Mer273.yContact _,Mer273.countsHigh t⟩

theorem routeKeep (s : Nat) : Transfer (a (keep s)) → Transfer (B (keep s)) →
    Transfer (A (keep s)) := Mer273.routeHigh _

theorem routeDirect (s : Nat) : Transfer (B (direct s)) → Transfer (A (direct s)) :=
  Mer273.routeHigh _ (directAux s)

theorem pay (rem : Remaining) (t : Nat) (h : Domain t) : Transfer (A t) := by
  have bj := rem (B t) (retainedB t).1 (retainedB t).2
  rcases h with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · exact routeKeep s (rem _ (retainedAUX s).1 (retainedAUX s).2) bj
  · exact routeDirect s bj

theorem restore (rem : Remaining) : K2Mer262.Remaining := by
  intro x live off
  by_cases h : Added x
  · obtain ⟨t,d,rfl⟩ := h
    exact pay rem t d
  · exact rem x live (fun e => e.elim off h)

theorem remaining_iff : K2Mer262.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)),restore⟩

theorem exact_delta (x : Nat) : (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Added x := by
  constructor
  · exact fun ⟨_,off,h⟩ => h.resolve_left off
  · rintro ⟨t,d,rfl⟩
    exact ⟨(fresh t).1,(fresh t).2,.inr ⟨t,d,rfl⟩⟩

theorem distinct : Function.Injective A := by
  intro t u e
  have h := value t
  rw [e,value u] at h
  have f := Nat.eq_of_mul_eq_mul_left (by decide : 0<2^399) h
  have k := Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (Nat.add_right_cancel f)
  unfold a at k
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3^291) (Nat.add_left_cancel k.symm)

theorem disjoint (s v : Nat) : A (keep s) ≠ A (direct v) :=
  fun e => parameters_ne s v (distinct e)

end Mer272R
