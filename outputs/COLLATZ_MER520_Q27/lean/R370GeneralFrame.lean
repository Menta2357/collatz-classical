import R370GeneralState
import R370LocalDensity

namespace R370GeneralFrame
open R370Multi
open R370UnboundedIndex (bits bits_length bits_injective bits_surjective unbounded_word_sound)
open R370LocalDensity (words_nodup)
open R370FiniteWalk (Word words multiplicity)
open R370PrefixMass (word_len)
open R370GeneralState (stateFail eventual_state_defect)
open R370CycleIteration (total_rat_le)
open R370OccupationBridge (totalRat)
open R370MeetingRoute (run)

def fp (F : Frame) (w : Word) (v : Nat) := F.decode (bits w) v

theorem fp_form (F : Frame) (w : Word) (v : Nat) :
    fp F w v=fp F w 0+2^w.length*v := by
  unfold fp; rw [Frame.decode_form,bits_length]
theorem fp_lt (F : Frame) (w : Word) : fp F w 0<2^w.length := by
  unfold fp; simpa [bits_length] using Frame.decode_lt F (bits w)
theorem fp_injective (F : Frame) (ok : F.valid) {w v : Word}
    (hlen : w.length=v.length) (he : fp F w 0=fp F v 0) : w=v := by
  apply bits_injective
  exact Frame.decode_injective ok (by simpa [bits_length] using hlen) he

theorem fp_total (F : Frame) (ok : F.valid) (n u : Nat) :
    ∃ w : Word,w.length=n ∧ fp F w 0=u%2^n := by
  obtain ⟨es,hl,he⟩ := Frame.decode_total F ok n u
  obtain ⟨w,hw⟩ := bits_surjective es
  refine ⟨w,?_,?_⟩
  · rw [←hw,bits_length] at hl; exact hl
  · unfold fp; rw [hw,he]

theorem fp_perm (F : Frame) (ok : F.valid) (n : Nat) :
    ((words n).map (fun w=>fp F w 0)).Perm (List.range (2^n)) := by
  have hn : ((words n).map (fun w=>fp F w 0)).Nodup := by
    apply (List.nodup_map_iff_inj_on (words_nodup n)).mpr
    intro w hw v hv eq
    exact fp_injective F ok ((word_len n w hw).trans (word_len n v hv).symm) eq
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro u
  rw [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [←word_len n w hw]; exact fp_lt F w
  · intro hu
    obtain ⟨w,hl,he⟩ := fp_total F ok n u
    rw [Nat.mod_eq_of_lt hu] at he
    refine ⟨w,?_,he⟩
    have hc := multiplicity n w
    rw [hl,if_pos rfl] at hc
    by_contra hn
    have hh : (words n).count w=0 := List.count_eq_zero.mpr hn
    omega

theorem frame_meet (F : Frame) (ok : F.valid) (w : Word) (v : Nat)
    (yes : run F.s w=⟨0,0⟩) :
    iter (F.lower (fp F w v)) w.length=iter (F.upper (fp F w v)) w.length := by
  simpa only [Nat.zero_add] using (unbounded_word_sound F ok w yes (t:=0) (v:=v)
      (x:=F.lower (fp F w v)) (y:=F.upper (fp F w v)) (Or.inl ⟨rfl,rfl⟩))

def frameFail (F : Frame) (n v u : Nat) : ℚ :=
  if iter (F.lower (u+2^n*v)) n=iter (F.upper (u+2^n*v)) n then 0 else 1

theorem frame_fail_le (F : Frame) (ok : F.valid) (n v : Nat) (w : Word) (hl : w.length=n) :
    frameFail F n v (fp F w 0)≤stateFail F.s w := by
  by_cases h : run F.s w=⟨0,0⟩
  · have hm := frame_meet F ok w v h
    rw [fp_form,hl] at hm
    simp [frameFail,hm,stateFail,h]
  · simp [stateFail,h,frameFail]; split <;> norm_num

theorem general_block_sum_le (F : Frame) (ok : F.valid) (n v : Nat) :
    ((List.range (2^n)).map (frameFail F n v)).sum≤totalRat n (stateFail F.s) := by
  have p := (fp_perm F ok n).map (frameFail F n v)
  have he := p.sum_eq
  rw [←he,List.map_map]
  exact total_rat_le n _ _ (fun w hw=>frame_fail_le F ok n v w hw)

theorem eventual_frame_defect (F : Frame) (ok : F.valid) (ε : ℚ) (he : 0<ε) :
    ∃ N : Nat, ∀ n : Nat,N≤n→∀ v : Nat,
      ((List.range (2^n)).map (frameFail F n v)).sum<ε*(2:ℚ)^n := by
  obtain ⟨N,hN⟩ := eventual_state_defect F.s ok.2.2.2 ε he
  exact ⟨N,fun n hn v=>(general_block_sum_le F ok n v).trans_lt (hN n hn)⟩

-- This Frame covers ALL indices i, not just the previous j(w) progression.
def allIndex : Frame := ⟨2,20,3,27,⟨2,2⟩⟩
theorem allIndex_valid : allIndex.valid := by
  unfold Frame.valid; simp [allIndex,Rel,p,Canon]
theorem allIndex_lower (i : Nat) : allIndex.lower i=3*i+2 := by simp [Frame.lower,allIndex]; omega
theorem allIndex_upper (i : Nat) : allIndex.upper i=27*i+20 := by simp [Frame.upper,allIndex]; omega

def globalTransferFail (n v u : Nat) : ℚ :=
  if iter (3*(u+2^n*v)+2) n=iter (27*(u+2^n*v)+20) n then 0 else 1

theorem allIndex_defect (ε : ℚ) (he : 0<ε) :
    ∃ N : Nat, ∀ n : Nat,N≤n→∀v : Nat,
      ((List.range (2^n)).map (globalTransferFail n v)).sum<ε*(2:ℚ)^n := by
  obtain ⟨N,hN⟩ := eventual_frame_defect allIndex allIndex_valid ε he
  refine ⟨N,?_⟩
  intro n hn v
  have h := hN n hn v
  have eq : frameFail allIndex n v = globalTransferFail n v := by
    funext u; unfold frameFail globalTransferFail; rw [allIndex_lower,allIndex_upper]
  rw [eq] at h
  exact h

end R370GeneralFrame
