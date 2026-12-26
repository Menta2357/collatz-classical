import MixedWords
namespace MergeK16
open Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open RecursiveK16 (Q E)
open MixedK16 (Move Moves cost oneMove liftMove)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

-- The two original tracks, with their actual common value.
theorem meeting (u : Nat) :
    TerrasClock.orbit (147+256*u) 8 = 47+81*u ∧
    TerrasClock.orbit (27*(147+256*u)-1) 8 = 47+81*u := by
  rw [show 27*(147+256*u)-1=3968+6912*u by omega]
  exact ⟨meet_sound ⟨147,256⟩ 8 ⟨47,81⟩ 0 (by decide +kernel) u,
         meet_sound ⟨3968,6912⟩ 8 ⟨47,81⟩ 0 (by decide +kernel) u⟩

theorem mergeQ (u : Nat) : Q (147+256*u) := by
  let s := 147+256*u
  have mid : Converges (27*s-1) ↔ Converges s := by
    have e := (meeting u).2.trans (meeting u).1.symm
    exact (converges_shift (27*s-1) 8).symm.trans
      ((iff_of_eq (congrArg Converges e)).trans (converges_shift s 8))
  have a : Converges (1763+3072*u) ↔ Converges (3968+6912*u) :=
    ⟨shift_meet ⟨1763,3072⟩ 2 ⟨3968,6912⟩ 0 (by decide +kernel) u,
     shift_meet ⟨3968,6912⟩ 0 ⟨1763,3072⟩ 2 (by decide +kernel) u⟩
  have b : Converges (147+256*u) ↔ Converges (588+1024*u) :=
    ⟨shift_meet ⟨147,256⟩ 0 ⟨588,1024⟩ 2 (by decide +kernel) u,
     shift_meet ⟨588,1024⟩ 2 ⟨147,256⟩ 0 (by decide +kernel) u⟩
  unfold s at mid
  rw [show 27*(147+256*u)-1=3968+6912*u by omega] at mid
  unfold Q E
  rw [show 4*(147+256*u)=588+1024*u by omega,show 3*(588+1024*u)-1=1763+3072*u by omega]
  exact a.trans (mid.trans b)

-- Keep the compiled two-base grammar intact and inject it into this extension.
inductive Base where
  | prior (b : MixedK16.Base)
  | merge

def Ends : Base → Nat → Prop
  | .prior b, s => MixedK16.Ends b s
  | .merge, s => ∃ u, s=147+256*u

def lengthBits (b : Base) : List Move → Nat
  | [] => match b with
    | .prior c => MixedK16.lengthBits c []
    | .merge => 8
  | i::xs => cost i + lengthBits b xs

def stride (b : Base) (xs : List Move) := 2^(lengthBits b xs)

inductive Derives (b : Base) : List Move → Nat → Prop where
  | stop {s : Nat} (e : Ends b s) : Derives b [] s
  | next {s t : Nat} {i : Move} {xs : List Move} (e : Moves i s t) (d : Derives b xs t) :
      Derives b (i::xs) s

theorem embed {b : MixedK16.Base} {xs : List Move} {s : Nat}
    (d : MixedK16.Derives b xs s) : Derives (.prior b) xs s := by
  induction d with
  | stop e => exact Derives.stop e
  | next e _ ih => exact Derives.next e ih

theorem sound {b : Base} {xs : List Move} {s : Nat} (d : Derives b xs s) : Q s := by
  induction d with
  | stop e =>
    cases b with
    | prior c => exact MixedK16.sound (MixedK16.Derives.stop (b:=c) e)
    | merge =>
      obtain ⟨w,rfl⟩ := e
      exact mergeQ w
  | @next s t i xs e _ ih =>
    cases i with
    | even => exact VariableK16.step e ih
    | odd => exact MixedK16.oddStep e ih

theorem priorResidue {b : MixedK16.Base} {s : Nat} (g : MixedK16.Ends b s) :
    s%256=219 := by
  cases b with
  | old => obtain ⟨w,rfl⟩ := g; omega
  | direct => have := OddK16.shape g; omega

theorem oneBase {b c : Base} {s : Nat} (e : Ends b s) (f : Ends c s) : b=c := by
  cases b <;> cases c
  · exact congrArg Base.prior (MixedK16.oneBase e f)
  · obtain ⟨w,rfl⟩ := f
    have := priorResidue e
    omega
  · obtain ⟨w,rfl⟩ := e
    have := priorResidue f
    omega
  · rfl

theorem noContinue {b : Base} {i : Move} {s t : Nat} (g : Ends b s) (e : Moves i s t) : False := by
  cases b with
  | prior c => exact MixedK16.noContinue (b:=c) g e
  | merge =>
    obtain ⟨w,rfl⟩ := g
    cases i with
    | even => have := VariableK16.shape e; omega
    | odd => have := MixedK16.shape e; omega

theorem uniqueWord {b : Base} {xs : List Move} {s : Nat} (d : Derives b xs s) :
    ∀ {c : Base} {ys : List Move} {v : Nat}, Derives c ys v → s=v → b=c ∧ xs=ys := by
  induction d with
  | stop g =>
    intro c ys v f eq
    subst v
    cases f with
    | stop e => exact ⟨oneBase g e,rfl⟩
    | next e _ => exact (noContinue g e).elim
  | next e _ ih =>
    intro c ys v f eq
    subst v
    cases f with
    | stop g => exact (noContinue g e).elim
    | next g q =>
      obtain ⟨rfl,rfl⟩ := oneMove e g
      obtain ⟨bc,xy⟩ := ih q rfl
      exact ⟨bc,congrArg (List.cons _) xy⟩

theorem disjoint {b : MixedK16.Base} {xs ys : List Move} {s : Nat}
    (d : Derives .merge xs s) (old : MixedK16.Derives b ys s) : False := by
  have e := (uniqueWord d (embed old) rfl).1
  cases e

theorem progression (b : Base) (xs : List Move) :
    ∃ r : Nat, r < stride b xs ∧ ∀ w : Nat, Derives b xs (r+stride b xs*w) := by
  induction xs with
  | nil =>
    cases b with
    | prior c =>
      obtain ⟨r,hr,d⟩ := MixedK16.progression c []
      exact ⟨r,hr,fun w => embed (d w)⟩
    | merge => exact ⟨147,by decide,fun w => Derives.stop ⟨w,rfl⟩⟩
  | cons i xs ih =>
    obtain ⟨r,hr,d⟩ := ih
    obtain ⟨S,hs,e⟩ := liftMove i (lengthBits b xs) r hr
    refine ⟨S,hs,?_⟩
    intro w
    obtain ⟨z,hz⟩ := e w
    exact Derives.next hz (d z)

theorem allWords (b : Base) (xs : List Move) :
    ∃ r : Nat, r < stride b xs ∧ ∀ w : Nat, Q (r+stride b xs*w) := by
  obtain ⟨r,hr,d⟩ := progression b xs
  exact ⟨r,hr,fun w => sound (d w)⟩

theorem freshWords (xs : List Move) :
    ∃ r : Nat, r < stride .merge xs ∧ ∀ w : Nat,
      let s := r+stride .merge xs*w;
      Q s ∧ ∀ b ys, ¬MixedK16.Derives b ys s := by
  obtain ⟨r,hr,d⟩ := progression .merge xs
  exact ⟨r,hr,fun w => ⟨sound (d w),fun _ _ => disjoint (d w)⟩⟩
end MergeK16
