import R370UnboundedIndex
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

namespace R370LocalDensity
open R370UnboundedIndex
open R370FiniteWalk (Word words multiplicity)
open R370PrefixMass (word_len)
open R370CycleIteration (failWord eventual_word_defect total_rat_le)
open R370OccupationBridge (totalRat)
open R370MeetingRoute (run)
open R370Multi

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply List.Nodup.append
    · exact ih.map (fun _ _ h=>List.cons.inj h |>.2)
    · exact ih.map (fun _ _ h=>List.cons.inj h |>.2)
    · intro w hw hv
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨v,_,he⟩ := List.mem_map.mp hv
      cases he

theorem param_nodup (n : Nat) :
    ((words n).map (fun w=>paramW w 0)).Nodup := by
  apply (List.nodup_map_iff_inj_on (words_nodup n)).mpr
  intro w hw v hv eq
  exact param_injective ((word_len n w hw).trans (word_len n v hv).symm) eq

theorem param_perm (n : Nat) :
    ((words n).map (fun w=>paramW w 0)).Perm (List.range (2^n)) := by
  apply (List.perm_ext_iff_of_nodup (param_nodup n) List.nodup_range).mpr
  intro u
  rw [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [←word_len n w hw]
    exact param_lt w
  · intro hu
    obtain ⟨w,hl,he⟩ := param_total n u
    rw [Nat.mod_eq_of_lt hu] at he
    refine ⟨w,?_,he⟩
    have hc := multiplicity n w
    rw [hl,if_pos rfl] at hc
    by_contra hn
    have hh : (words n).count w=0 := List.count_eq_zero.mpr hn
    omega

def blockFail (n v u : Nat) : ℚ :=
  if iter (3*j (u+2^n*v)+2) (39+n)=iter (27*j (u+2^n*v)+20) (39+n) then 0 else 1

theorem block_fail_le (n v : Nat) (w : Word) (hl : w.length=n) :
    blockFail n v (paramW w 0)≤failWord w := by
  by_cases h : run R370CycleIteration.initial.q w=⟨0,0⟩
  · have hm := meet_on_cylinder w v h
    rw [param_form,hl] at hm
    simp [blockFail,hm,failWord,h]
  · simp [failWord,h,blockFail]
    split <;> norm_num

theorem block_sum_le (n v : Nat) :
    ((List.range (2^n)).map (blockFail n v)).sum ≤ totalRat n failWord := by
  have p := (param_perm n).map (blockFail n v)
  have he := p.sum_eq
  rw [← he,List.map_map]
  exact total_rat_le n (fun w=>blockFail n v (paramW w 0)) failWord
    (fun w hw=>block_fail_le n v w hw)

-- Uniform over every aligned dyadic block of the exact parameter j.
theorem eventual_block_defect (ε : ℚ) (he : 0<ε) :
    ∃ N : Nat, ∀ n : Nat, N≤n → ∀ v : Nat,
      ((List.range (2^n)).map (blockFail n v)).sum<ε*(2:ℚ)^n := by
  obtain ⟨N,hN⟩ := eventual_word_defect ε he
  exact ⟨N,fun n hn v=>(block_sum_le n v).trans_lt (hN n hn)⟩

end R370LocalDensity
