import Q19Decode

namespace RepairCore
open TerrasClock (orbit orbit_add)
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted
open Q19Decode (Walk)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Hi (s : Nat) := 27*s-1
def End (s : Nat) : Prop :=
  (∃ i, Q19Rec.Ended i s) ∨ ∃ k : Nat, k ≤ 16 ∧ orbit s k = orbit (Hi s) k

/-- Only the current pair is tested. The rank on external obligations is unchanged. -/
def Jump (s r : Nat) : Prop :=
  ∃ k : Nat, 0<k ∧ k≤16 ∧ orbit s k=r ∧ orbit (Hi s) k=Hi r

inductive Route (strict : Bool) : Nat → Prop
| stop {s} : End s → Route strict s
| move {s r} : Jump s r → (strict=true → 0<r ∧ r<s) → Route strict r → Route strict s

def Pass := Route true

/-- The progress criterion makes no reference to the existence of a successful path. -/
theorem progress (D : Nat → Prop)
    (step : ∀ s, D s → End s ∨ ∃ r, Jump s r ∧ 0<r ∧ r<s ∧ D r)
    (s : Nat) (d : D s) : Pass s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rcases step s d with e | ⟨r,j,p,lt,dr⟩
    · exact .stop e
    · exact .move j (fun _ => ⟨p,lt⟩) (ih r lt dr)

theorem sound {b s} (r : Route b s) : Converges s ↔ Converges (Hi s) := by
  induction r with
  | @stop s e =>
    rcases e with ⟨i,g⟩ | ⟨k,_,eq⟩
    · exact ⟨Q19Rec.terminal g, Rec167.terminal g⟩
    · exact (converges_shift s k).symm.trans
        ((iff_of_eq (congrArg Converges eq)).trans (converges_shift (Hi s) k))
  | @move s r j _ _ ih =>
    obtain ⟨k,_,_,l,h⟩ := j
    have a := converges_shift s k
    have c := converges_shift (Hi s) k
    rw [l] at a
    rw [h] at c
    exact a.symm.trans (ih.trans c)

theorem relax {s} (r : Pass s) : Route false s := by
  unfold Pass at r
  induction r with
  | stop e => exact .stop e
  | move j _ _ ih => exact .move j (by intro h; contradiction) ih

theorem seven (k : Nat) : orbit (113+128*k) 7 = 8+9*k ∧
    orbit (Hi (113+128*k)) 7 = Hi (8+9*k) := by
  unfold Hi
  rw [show 27*(113+128*k)-1=3050+3456*k by omega,show 27*(8+9*k)-1=215+243*k by omega]
  exact ⟨meet_sound ⟨113,128⟩ 7 ⟨8,9⟩ 0 (by decide +kernel) k,
         meet_sound ⟨3050,3456⟩ 7 ⟨215,243⟩ 0 (by decide +kernel) k⟩

theorem lift {s e n : Nat} (w : Walk n s e) (p : Pass e) : Pass s := by
  induction w with
  | nil _ => exact p
  | step k _ ih =>
    exact .move ⟨7,by decide,by decide,seven k⟩ (fun _ => ⟨by omega,(Q19Rec.descent k).1⟩) (ih p)

theorem rejects {s e n : Nat} (w : Walk n s e) (ev : e%2=0) :
    ¬ ∃ tag i, Q19Rec.Derives tag i s := by
  induction w with
  | nil s =>
    rintro ⟨_,i,d⟩
    cases d with
    | base h => cases h <;> omega
    | step k _ => omega
  | step k _ ih =>
    rintro ⟨_,i,d⟩
    generalize he : 113+128*k=v at d
    cases d with
    | base h => cases h <;> omega
    | step j h =>
      have : k=j := by omega
      subst j
      exact ih ev ⟨_,_,h⟩

theorem hit118 (v : Nat) : Pass (118+8192*v) := by
  refine .stop (.inr ⟨13,by decide,?_⟩)
  rw [show Hi (118+8192*v)=3185+221184*v by unfold Hi; omega]
  exact meet_sound ⟨118,8192⟩ 13 ⟨3185,221184⟩ 13 (by decide +kernel) v

theorem hit354 (v : Nat) : Pass (354+8192*v) := by
  refine .stop (.inr ⟨13,by decide,?_⟩)
  rw [show Hi (354+8192*v)=9557+221184*v by unfold Hi; omega]
  exact meet_sound ⟨354,8192⟩ 13 ⟨9557,221184⟩ 13 (by decide +kernel) v

/-- A new descent even when the last term is even. -/
theorem jump226 (v : Nat) : Jump (226+256*v) (8+9*v) ∧ 8+9*v<226+256*v := by
  refine ⟨⟨8,by decide,by decide,?_,?_⟩,by omega⟩
  · exact meet_sound ⟨226,256⟩ 8 ⟨8,9⟩ 0 (by decide +kernel) v
  · unfold Hi
    rw [show 27*(226+256*v)-1=6101+6912*v by omega,show 27*(8+9*v)-1=215+243*v by omega]
    exact meet_sound ⟨6101,6912⟩ 8 ⟨215,243⟩ 0 (by decide +kernel) v
end RepairCore
