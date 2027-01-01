import P53Obstruction

namespace P53Balance
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0P53Phase55_57_69 (Prior)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pending91 : Live 91 := by
  have hu : P53Three.U 91 := by
    apply P53Three.uOfSafe (by unfold P53Three.Safe; decide)
    · generalize eq : 91 = i
      rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · generalize eq : 91 = i
      rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at eq <;> omega
  refine ⟨(P53Local521.liveSpec 91).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; decide⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; decide : ¬P53Local322.Target 91) prev
  · exact (by unfold Holdout37.Target; decide : ¬Holdout37.Target 91) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; decide : ¬CollatzResidualBase0Rank0P53Phase39_677.Added 91) last
  · exact (by unfold P53Local29.Target; decide : ¬P53Local29.Target 91) ph29
  · exact (by unfold P53Local376.Target; decide : ¬P53Local376.Target 91) both
  · exact (by unfold P53Local43.Target; decide : ¬P53Local43.Target 91) ph43
  · exact (by unfold P53Local49.Target; decide : ¬P53Local49.Target 91) ph49

theorem x91 : Has (X 91) (-5) := ⟨59,by decide +kernel,by decide +kernel⟩
theorem y91 : Has (Y 91) (-8) := ⟨86,by decide +kernel,by decide +kernel⟩

/-- Finite sums, allowing repetitions. Each generator has BOTH physical
    witnesses and comes from an independently certified terminal. -/
inductive Span (base : Nat → Prop) : Int → Prop where
  | zero : Span base 0
  | leaf {i s t} (b : base i) (x : Has (X i) s) (y : Has (Y i) t) :
      Span base (s-t+4)
  | add {a b} : Span base a → Span base b → Span base (a+b)

def Lift (base : Nat → Prop) (i : Nat) : Prop :=
  ∀ s, Has (X i) s → ∃ t, Has (Y i) t ∧ Span base (s-t+4)

theorem liftChain {base : Nat → Prop} {y dy x dx js} (e : Chain y dy x dx js)
    (p : 0<dx) (q : 0<dy) (terms : ∀ j ∈ js, Lift base j) {s : Int} (h : Has x s) :
    ∃ t, Has y t ∧ Span base (s - (val dx : Int) - (t - (val dy : Int))) := by
  induction e generalizing s with
  | finish link =>
    obtain ⟨t,ht,eq⟩ := invariant p q link h
    exact ⟨t,ht,by rw [eq,Int.sub_self]; exact .zero⟩
  | @step x dx j d rest pos first tail ih =>
    obtain ⟨u,hu,eq⟩ := invariant p (by omega) first h
    obtain ⟨v,hv,price⟩ := terms j (by simp) _ hu
    obtain ⟨t,ht,acc⟩ := ih (by omega) (fun n hn => terms n (List.mem_cons_of_mem j hn)) hv
    have := gap d pos
    refine ⟨t,ht,?_⟩
    rw [show s - (val dx : Int) - (t - (val dy : Int)) =
      (u-v+4) + (v - (val (27*d) : Int) - (t - (val dy : Int))) by omega]
    exact .add price acc

theorem reachSpan {base : Nat → Prop} {rel : Nat → Nat → Prop}
    (wf : WellFounded rel) (pay : ∀ i, base i → Transfer i) (menu : Menu base rel) :
    ∀ a, Live a → Lift base a := by
  have terminal : ∀ i, base i → Lift base i := by
    intro i b s hx
    obtain ⟨k,hk⟩ := pay i b (by obtain ⟨n,hn,_⟩ := hx; exact ⟨n,hn⟩)
    have hy : Has (Y i) (score (Y i) k) := ⟨k,hk,rfl⟩
    exact ⟨_,hy,.leaf b hx hy⟩
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro live
    rcases menu a live with b | ⟨js,⟨d,pos,r⟩,valid⟩
    · exact terminal a b
    intro s hx
    have terms : ∀ j ∈ js, Lift base j :=
      fun j m => (valid j m).elim (terminal j) (fun l => ih j l.2 l.1)
    obtain ⟨t,ht,sp⟩ := liftChain r (by omega) (by omega) terms hx
    have := gap d pos
    refine ⟨t,ht,?_⟩
    rw [show s-t+4 = s - (val (3*d) : Int) - (t - (val (27*d) : Int)) by omega]
    exact sp

theorem bothUnits {base : Nat → Prop} (n : Span base (-10)) (p : Span base 7) :
    Span base 1 ∧ Span base (-1) := by
  have m := Span.add n n
  have x := Span.add (Span.add p p) p
  exact ⟨Span.add m x,Span.add (Span.add (Span.add m m) n) (Span.add (Span.add x x) p)⟩

theorem generate {base : Nat → Prop} (u : Span base 1 ∧ Span base (-1)) :
    ∀ z, Span base z := by
  have all : ∀ n : Nat, Span base (n : Int) ∧ Span base (-(n : Int)) := by
    intro n
    induction n with
    | zero => exact ⟨.zero,.zero⟩
    | succ n ih =>
      refine ⟨?_,?_⟩
      · rw [show ((n+1 : Nat) : Int) = (n : Int)+1 by omega]
        exact .add ih.1 u.1
      · rw [show -((n+1 : Nat) : Int) = -(n : Int)+(-1) by omega]
        exact .add ih.2 u.2
  intro z
  by_cases p : 0 ≤ z
  · have eq : (z.toNat : Int) = z := by omega
    exact eq ▸ (all z.toNat).1
  · have eq : -((-z).toNat : Int) = z := by omega
    exact eq ▸ (all (-z).toNat).2

/-- A necessary terminal test for ANY well-founded ordering.
    It does not assert activation of a route at an arbitrary input. -/
theorem terminalTest (base : Nat → Prop) (rel : Nat → Nat → Prop)
    (wf : WellFounded rel) (pay : ∀ i, base i → Transfer i) (menu : Menu base rel) :
    ∀ z : Int, Span base z := by
  have all := reachSpan wf pay menu
  obtain ⟨s,hs,n⟩ := all 73 pending73 _ x73
  obtain ⟨t,ht,p⟩ := all 91 pending91 _ x91
  rw [unique hs y73] at n
  rw [unique ht y91] at p
  exact generate (bothUnits n p)

/-- The cheapest test of the condition alone: two explicit base indices
    suffice for the additive constraint. This is not a selector. -/
theorem calibrated : ∀ z : Int, Span (fun i => i=73 ∨ i=91) z :=
  generate (bothUnits (.leaf (Or.inl rfl) x73 y73) (.leaf (Or.inr rfl) x91 y91))

end P53Balance
