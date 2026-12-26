import Rec167
namespace Q19Decode
open Phase85Unweighted CentralBridge
open Q19Rec (Derives Ended)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def v2 (x : Nat) : Nat :=
  if h : x>0 ∧ x%2=0 then v2 (x/2)+1 else 0
termination_by x
decreasing_by omega

theorem factor (x : Nat) (hx : 0<x) : ∃ d : Nat, d%2=1 ∧ x=2^(v2 x)*d := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [v2]
    split
    · obtain ⟨d,o,e⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨d,o,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,← e]
      omega
    · exact ⟨x,by omega,by simp⟩

def U (s : Nat) := 17*s-1
def depth (s : Nat) := v2 (U s)/7
def rest (s : Nat) := v2 (U s)%7
def last (s : Nat) := (1+9^depth s*(U s/128^depth s))/17
def Accept (s : Nat) := 0<depth s ∧ ∃ tag, Ended tag (last s)

inductive Walk : Nat → Nat → Nat → Prop
| nil (s : Nat) : Walk 0 s s
| step {n e : Nat} (k : Nat) (w : Walk n (8+9*k) e) : Walk (n+1) (113+128*k) e

private theorem stop {e r d : Nat} (hr : r<7) (o : d%2=1) (he : 17*e=1+2^r*d) :
    e%128≠113 ∧ (e%2=0 ↔ r=0) := by
  have H : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem build (n s r d : Nat) (hs : 0<s) (hr : r<7) (o : d%2=1)
    (eq : U s=128^n*(2^r*d)) :
    ∃ e, Walk n s e ∧ 17*e=1+9^n*(2^r*d) ∧ e%128≠113 ∧ (e%2=0 ↔ r=0) := by
  induction n generalizing s d with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq ⊢
    unfold U at eq
    have e : 17*s=1+2^r*d := by omega
    exact ⟨s,.nil s,e,stop hr o e⟩
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    unfold U at eq
    have shape : s=113+128*(s/128) := by omega
    let k := s/128
    have nxt : U (8+9*k)=128^n*(2^r*(9*d)) := by
      rw [show 128^n*(2^r*(9*d))=9*(128^n*(2^r*d)) by ac_rfl]
      unfold U k
      omega
    obtain ⟨e,w,f,g,p⟩ := ih (8+9*k) (9*d) (by omega) (by omega) nxt
    refine ⟨e,?_,?_,g,p⟩
    · rw [shape];exact .step k w
    · rw [f,Nat.pow_succ]
      congr 1
      ac_rfl

theorem decode (s : Nat) (hs : 0<s) :
    Walk (depth s) s (last s) ∧ 17*last s=1+9^depth s*(U s/128^depth s) ∧
    last s%128≠113 ∧ (last s%2=0 ↔ rest s=0) := by
  obtain ⟨d,o,e⟩ := factor (U s) (by unfold U; omega)
  have div : U s=128^depth s*(2^rest s*d) := by
    have v : v2 (U s)=7*depth s+rest s := by unfold depth rest;omega
    conv => lhs;rw [e,v,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
  have quo : U s/128^depth s=2^rest s*d := by
    conv => lhs;arg 1;rw [div]
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))
  obtain ⟨x,w,f,g,p⟩ := build (depth s) s (rest s) d hs (Nat.mod_lt _ (by decide)) o div
  rw [←quo] at f
  have id : last s=x := by unfold last;omega
  rw [id]
  exact ⟨w,f,g,p⟩

private theorem noEnd {tag k : Nat} (e : Ended tag (113+128*k)) : False := by
  generalize eq : 113+128*k=s at e
  cases e <;> omega

private theorem peel {tag k n : Nat} :
    Derives tag (n+1) (113+128*k) ↔ Derives tag n (8+9*k) := by
  refine ⟨fun d => ?_,fun d => .step k d⟩
  generalize eq : 113+128*k=s at d
  cases d with
  | step j w =>
    have : j=k := by omega
    subst j
    exact w

private theorem along {n s e : Nat} (w : Walk n s e) (g : e%128≠113) (tag j : Nat) :
    Derives tag j s ↔ j=n ∧ Ended tag e := by
  induction w generalizing j with
  | nil s =>
    constructor
    · intro d
      cases d with
      | base b => exact ⟨rfl,b⟩
      | step => omega
    · rintro ⟨rfl,b⟩
      exact .base b
  | step k w ih =>
    cases j with
    | zero =>
      constructor
      · intro d
        cases d with
        | base b => exact False.elim (noEnd b)
      · omega
    | succ j => rw [peel,ih g,Nat.succ.injEq]

private theorem bound {j s f : Nat} (v : Walk j s f) :
    ∀ n e, Walk n s e → e%128≠113 → j≤n := by
  induction v with
  | nil => intros;omega
  | step k _ ih =>
    intro n e u stopE
    generalize eq : 113+128*k=y at u
    cases u with
    | nil => omega
    | step l t =>
      have : l=k := by omega
      subst l
      exact Nat.succ_le_succ (ih _ _ t stopE)

theorem maximal {j s f : Nat} (hs : 0<s) (v : Walk j s f) : j≤depth s :=
  bound v _ _ (decode s hs).1 (decode s hs).2.2.1

theorem exactDepth {s : Nat} (hs : 0<s) (tag n : Nat) :
    Derives tag n s ↔ n=depth s ∧ Ended tag (last s) :=
  along (decode s hs).1 (decode s hs).2.2.1 tag n

theorem unique {s i j : Nat} (hs : 0<s) (a : Ended i (last s)) (b : Ended j (last s)) :
    i=j := (Q19Rec.unique ((exactDepth hs i _).mpr ⟨rfl,a⟩)
      ((exactDepth hs j _).mpr ⟨rfl,b⟩)).1

theorem evenReject {s : Nat} (hs : 0<s) (r : rest s=0) : ¬Accept s := by
  have p := (decode s hs).2.2.2.mpr r
  rintro ⟨_,i,d⟩
  generalize e : last s=y at d
  cases d <;> omega

theorem accepted {s : Nat} (hs : 0<s) :
    (∃ i n, Derives i (n+1) s) ↔ Accept s := by
  constructor
  · rintro ⟨i,n,d⟩
    obtain ⟨e,h⟩ := (exactDepth hs i _).mp d
    exact ⟨by omega,i,h⟩
  · rintro ⟨p,i,h⟩
    exact ⟨i,depth s-1,(exactDepth hs i _).mpr ⟨by omega,h⟩⟩

theorem guard1021 (t : Nat) : Q19Rec.Guard t ↔ Accept (Q19Second.z.at t) :=
  accepted (by dsimp [Q19Second.z,Prog.at];omega)

theorem seed167 (c : Nat) : Rec167.Seed c ↔
    (1+3*c)%8=0 ∧ Accept ((1+3*c)/8) := by
  constructor
  · rintro ⟨tag,n,s,e,d⟩
    have a := (accepted (s:=s) (by omega)).mp ⟨tag,n,d⟩
    exact ⟨by omega,by rwa [show (1+3*c)/8=s by omega]⟩
  · rintro ⟨g,a⟩
    obtain ⟨tag,n,d⟩ := (accepted (s:=(1+3*c)/8) (by omega)).mpr a
    exact ⟨tag,n,_,by omega,d⟩

theorem domain167 (u h a b t : Nat) : Rec167.Domain u h a b t ↔
    1≤h ∧ 243*K16Q64.z.at u+86=2^(5+2*h)*b ∧
    3^(h+2)*b=1+2^(5+2*a)*t ∧ (1+3*(3^a*t))%8=0 ∧ Accept ((1+3*(3^a*t))/8) := by
  unfold Rec167.Domain
  rw [seed167]
end Q19Decode
