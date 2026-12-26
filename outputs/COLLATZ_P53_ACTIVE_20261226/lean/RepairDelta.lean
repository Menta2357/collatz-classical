import RepairNet

namespace RepairDelta
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open K16Rest28Q19LastThreeOneUnion
open RepairBoth RepairCore RepairNet
open Q19Second (org)
open Q19Decode (Walk)
open K16Q64 (A)
set_option maxHeartbeats 4500000
set_option maxRecDepth 32768

def Added (i : Nat) := (∃ t, Guard1021 t ∧ i=org t) ∨
    ∃ u h a b t s, Frame u h a b t s ∧ Repaired s ∧ i=A.at u
def Updated (i : Nat) := NexoR7Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

-- A request for a previously removed index must be expanded one level.
-- All secondary requests still decrease from the very same origin.
theorem below {i} (get : Rest28Triple.Get i) : ExpandedK16.BelowParent i := by
  intro j lj oj _ down
  by_cases ej : Rest28Triple.Extra j
  · obtain ⟨w,g,rfl⟩ := ej
    apply Rest28Triple.route w (Rest28Triple.bridge g)
    intro r lr out d
    exact get r lr out (by unfold P53Balance.NewDown at down d ⊢; omega)
  · exact get j lj (fun c => c.elim oj ej) down

theorem paid (i : Nat) (add : Added i) (get : Rest28Triple.Get i) : Transfer i := by
  rcases add with ⟨t,g,rfl⟩|⟨u,h,a,b,t,s,f,g,rfl⟩
  · exact (result1021 t g).2.2 get
  · exact (result167 f g).2 (below get)

theorem inclusion (i : Nat) (add : Added i) : LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  rcases add with ⟨t,g,rfl⟩|⟨u,h,a,b,t,s,f,g,rfl⟩
  · exact ⟨(result1021 t g).1,(result1021 t g).2.1⟩
  · exact ⟨(K16ExpandedFresh.fresh u).1,(K16ExpandedFresh.fresh u).2⟩

theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 := by
  apply LastEvenDelta.restoreWith (fun i => (LastEvenDelta.Added i ∨ NexoR7Delta.Added i) ∨ Added i)
  · intro i h get
    rcases h with (l|n)|r
    · exact LastEvenDelta.paid i l get
    · exact NexoR7Delta.paid i n get
    · exact paid i r get
  · intro i live out
    apply rem i live
    rintro (((prev|last)|r7)|new)
    · exact out (.inl prev)
    · exact out (.inr (.inl (.inl last)))
    · exact out (.inr (.inl (.inr r7)))
    · exact out (.inr (.inr new))

theorem after_previous : NexoR7Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun prev i live out => prev i live (fun h => out (.inl h)),
   fun rem => NexoR7Delta.after_active.mp
     (K16Rest28Q19LastThreeOneUnion.remaining_iff.mp (restore_local rem))⟩

theorem after_active : RemainingCandidate ↔ RemainingCandidateLocal :=
  NexoR7Delta.after_active.trans after_previous

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  NexoR7Delta.convergence_iff_remaining.trans after_previous

theorem exact_delta_after_previous (i : Nat) :
    (LiveNow i ∧ ¬NexoR7Delta.Updated i ∧ Updated i) ↔ (Added i ∧ ¬NexoR7Delta.Updated i) := by
  constructor
  · rintro ⟨_,out,old|added⟩
    · exact (out old).elim
    · exact ⟨added,out⟩
  · rintro ⟨added,out⟩
    exact ⟨(inclusion i added).1,out,.inr added⟩

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Candidate i ∧ Updated i) ↔
      (((LastEvenDelta.Added i ∨ NexoR7Delta.Added i) ∨ Added i) ∧ ¬Candidate i) := by
  constructor
  · rintro ⟨_,out,((old|last)|nexo)|added⟩
    · exact (out old).elim
    · exact ⟨.inl (.inl last),out⟩
    · exact ⟨.inl (.inr nexo),out⟩
    · exact ⟨.inr added,out⟩
  · rintro ⟨(last|nexo)|added,out⟩
    · exact ⟨(LastEvenDelta.inclusion i last).1,out,.inl (.inl (.inr last))⟩
    · exact ⟨(NexoR7Delta.inclusion i nexo).1,out,.inl (.inr nexo)⟩
    · exact ⟨(inclusion i added).1,out,.inr added⟩

private theorem walk1 {s e : Nat} (shape : s%128=113) (eq : 9*s+7=128*e) : Walk 1 s e := by
  let k := (s-113)/128
  have r := Walk.step k (Walk.nil (8+9*k))
  rw [show 113+128*k=s by unfold k;omega,show 8+9*k=e by unfold k;omega] at r
  exact r

theorem no_pivot {u h a b t s} (f : Frame u h a b t s) : u%32768≠9062 := by
  obtain ⟨hh,e,_⟩ := f
  have dv : 128 ∣ (243*K16Q64.z.at u+86) := by
    rw [e]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 7≤5+2*h by omega)) (Nat.dvd_mul_right _ _)
  have eq := Nat.mod_eq_zero_of_dvd dv
  dsimp only [K16Q64.z,Prog.at] at eq
  intro hp
  have eu : u=9062+32768*(u/32768) := by omega
  rw [eu] at eq
  omega

theorem net167 {u h a b t s} (f : Frame u h a b t s) (g : Repaired s) :
    LiveNow (A.at u) ∧ ¬NexoR7Delta.Updated (A.at u) ∧ Updated (A.at u) :=
  (exact_delta_after_previous _).mpr
    ⟨.inr ⟨u,h,a,b,t,s,f,g,rfl⟩,(fresh167 f (reentry g).1 (reentry g).2.2 (no_pivot f)).2⟩

def Net (i : Nat) := LiveNow i ∧ ¬NexoR7Delta.Updated i ∧ Updated i

theorem all_depths167 (R h a n : Nat) (hh : 1≤h) (r : R=118 ∨ R=354) :
    ∃ u, ∀ w : Nat, Net (A.at (u+2^(10+2*h+2*a+(3+(13+7*(n+1))))*w)) := by
  obtain ⟨u,p⟩ := crt167 R 13 h a n hh
  refine ⟨u,fun w => ?_⟩
  obtain ⟨b,t,s,f,l⟩ := p w
  exact net167 f (positive l r)

private theorem separate (u v : Nat) : A.at u≠org v := by
  intro eq
  have x : A.at u%2048=167 := by dsimp only [A,Prog.at];omega
  have y : org v%2048=1021 := by unfold org Q19Mask.org Rest28Shadow34.a Rest28Shadow34.ad;omega
  rw [eq,y] at x
  contradiction

theorem retain {i : Nat} (old : ¬K17FirstTwo.Candidate i)
    (off167 : i%2048≠167) (off1021 : i%2048≠1021) : ¬Updated i := by
  rintro (prev|⟨t,_,rfl⟩|⟨u,_,_,_,_,_,_,_,rfl⟩)
  · exact NexoR7Delta.retain old off167 off1021 prev
  · exact off1021 (by unfold org Q19Mask.org Rest28Shadow34.a Rest28Shadow34.ad; omega)
  · exact off167 (by dsimp only [A,Prog.at];omega)

theorem unpaid167 {u h a b t s n} (f : Frame u h a b t s)
    (l : Landing 65536 16 (n+1) s) :
    LiveNow (A.at u) ∧ ¬Updated (A.at u) := by
  have sh : s%128=113 := by obtain ⟨_,w⟩ := l; cases w;omega
  have fail := negative l
  have fresh := fresh167 f sh fail.2 (no_pivot f)
  refine ⟨fresh.1,?_⟩
  rintro (old|⟨v,_,eq⟩|⟨v,H,B,D,T,S,F,g,eq⟩)
  · exact fresh.2 old
  · exact separate _ _ eq
  · have same : v=u := by dsimp only [A,Prog.at] at eq;omega
    subst v
    have e := F.2.2.2
    have e' := f.2.2.2
    have cs := unique_c f F.2.1 F.2.2.1 (by omega)
    have : S=s := by omega
    subst S
    exact fail.1 (reentry g).2.1

theorem all_depths_unpaid167 (h a n : Nat) (hh : 1≤h) :
    ∃ u, ∀ w : Nat,
      let i := A.at (u+2^(10+2*h+2*a+(3+(16+7*(n+1))))*w)
      LiveNow i ∧ ¬Updated i := by
  obtain ⟨u,p⟩ := crt167 65536 16 h a n hh
  refine ⟨u,fun w => ?_⟩
  obtain ⟨b,t,s,f,l⟩ := p w
  exact unpaid167 f l

theorem line1021 (v : Nat) : Guard1021 (668405+1048576*v) := by
  refine positive (n:=0) (R:=354) ?_ (.inr rfl)
  refine ⟨31406491826175013030245733374516019747+49269609804781974438694403402127765867*v, walk1 ?_ ?_⟩ <;>
    dsimp only [Q19Second.z,Prog.at] <;> omega

theorem other1021 (v : Nat) : Guard1021 (610549+1048576*v) := by
  refine positive (n:=0) (R:=118) ?_ (.inl rfl)
  refine ⟨28688002613313507604673239436800962353+49269609804781974438694403402127765867*v, walk1 ?_ ?_⟩ <;>
    dsimp only [Q19Second.z,Prog.at] <;> omega

theorem blocked1021 (v : Nat) : Landing 65536 16 1 (Q19Second.z.at (581621+8388608*v)) := by
  refine ⟨3416094750860344361485874058492929206+49269609804781974438694403402127765867*v, walk1 ?_ ?_⟩ <;>
    dsimp only [Q19Second.z,Prog.at] <;> omega

theorem net1021 : Net (org 668405) := by
  have g : Guard1021 668405 := line1021 0
  exact (exact_delta_after_previous _).mpr
    ⟨.inl ⟨_,g,rfl⟩,fresh1021 (by decide) (reentry g).2.2 test668405⟩

theorem unpaid1021 : LiveNow (org 17358837) ∧ ¬Updated (org 17358837) := by
  have l : Landing 65536 16 (0+1) (Q19Second.z.at 17358837) := blocked1021 2
  have fail := negative l
  refine ⟨(Rest28Mixed.fresh (Q19Mask.w (Q19Second.u 17358837))).1,?_⟩
  rintro (old|⟨v,g,eq⟩|⟨u,_,_,_,_,_,_,_,eq⟩)
  · exact fresh1021 (by decide) fail.2 test17358837 old
  · have same : v=17358837 := by
      dsimp only [org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad] at eq
      omega
    subst v
    exact fail.1 (reentry g).2.1
  · exact separate _ _ eq.symm

end RepairDelta
