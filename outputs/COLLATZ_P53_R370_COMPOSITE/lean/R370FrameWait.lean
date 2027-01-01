import R370FirstSign
import R370Words
import R370ValuationThree

/-! Finite waiting words and physical parity prefixes, with a signed offset.
The word records parities of the current lower arm, not digits of the input. -/
namespace R370FrameWait
open R370Multi (Frame Bit)
open R370FirstSign (first Flat none_iff)
open R370FiniteWalk (Word words multiplicity)
open R370ParityPrefix (Agree agree_succ affine_iff odd_slope)
open R370ValuationThree (s)

def bit (e : Bool) : Bit := ⟨e.toNat,by cases e <;> decide⟩
def asBool (e : Bit) : Bool := decide (e.val=1)
def bits (w : Word) : List Bit := w.map bit
def code (F : Frame) (w : Word) : Nat := F.decode (bits w) 0

private theorem bit_back (e : Bit) : bit (asBool e) = e := by
  apply Fin.ext
  by_cases h : e.val=1
  · rw [asBool,decide_eq_true h]; exact h.symm
  · rw [asBool,decide_eq_false h]; change 0=e.val; omega

private theorem bool_back (e : Bool) : asBool (bit e) = e := by
  cases e <;> decide

private theorem bits_back (es : List Bit) : bits (es.map asBool) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.map_cons]; change bit (asBool e) :: bits (es.map asBool)=_
                    rw [bit_back, ih]

private theorem word_back (w : Word) : (bits w).map asBool = w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change asBool (bit e) :: (bits w).map asBool=_
    rw [bool_back, ih]

-- Shows carries either orientation. Equality of parities is invariant under exchange.
private theorem head_match {F : Frame} (ok : F.valid) {u x y : Nat} (h : F.Shows u x y) :
    x%2=y%2 ↔ F.s.B%2=0 := by
  have p := R370Multi.second_ok (Frame.affine ok u)
  unfold R370Multi.second at p
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem physical_shows (F : Frame) (ok : F.valid) (w : Word) (v x y : Nat)
    (seen : F.Shows (F.decode (bits w) v) x y) :
    first F.s w = none ↔ Agree x y w.length := by
  induction w generalizing F x y with
  | nil => simp [first, Agree]
  | cons b w ih =>
    rw [first, List.length_cons, agree_succ, head_match ok seen]
    by_cases h : F.s.B%2=0
    · rw [if_pos h, and_iff_right h]
      have edge := Frame.edge_shows (F:=F) (e:=bit b)
        (v:=(F.edge (bit b)).decode (bits w) v) (l:=x) (r:=y) seen
      have tail := ih (F.edge (bit b)) (Frame.edge_ok ok _) _ _ edge
      rw [Frame.edge_state ok] at tail
      exact tail
    · simp [h]

theorem physical (F : Frame) (ok : F.valid) (w : Word) :
    first F.s w = none ↔ Agree (F.lower (code F w)) (F.upper (code F w)) w.length :=
  physical_shows F ok w 0 _ _ (.inl ⟨rfl,rfl⟩)

theorem flat_physical (F : Frame) (ok : F.valid) (hd : 0<F.s.d) (w : Word) :
    Flat F.s w ↔ Agree (F.lower (code F w)) (F.upper (code F w)) w.length :=
  (none_iff F.s w hd).symm.trans (physical F ok w)

theorem physical_tail (F : Frame) (ok : F.valid) (w : Word) (v : Nat) :
    first F.s w = none ↔ Agree (F.lower (code F w+2^w.length*v))
                              (F.upper (code F w+2^w.length*v)) w.length := by
  have t := physical_shows F ok w v (F.lower (F.decode (bits w) v))
    (F.upper (F.decode (bits w) v)) (.inl ⟨rfl,rfl⟩)
  rw [Frame.decode_form] at t
  simpa only [code,bits,List.length_map] using t

def condition (F : Frame) (n u : Nat) : Prop :=
  (2:Int)^n ∣ ((3:Int)^F.s.d-1)*((F.x:Int)+(F.a:Int)*u)+F.s.B

instance (F : Frame) (n u : Nat) : Decidable (condition F n u) := by
  unfold condition
  infer_instance

theorem congruence (F : Frame) (ok : F.valid) (n u : Nat) :
    Agree (F.lower u) (F.upper u) n ↔ condition F n u := by
  have rel := Frame.affine ok u
  unfold R370Multi.Rel R370Multi.p at rel
  rw [Int.natCast_pow] at rel
  rw [affine_iff (F.lower u) (F.upper u) F.s.d n F.s.B rel]
  unfold condition Frame.lower
  rw [Int.natCast_add,Int.natCast_mul]

theorem no_jump_iff (F : Frame) (ok : F.valid) (w : Word) :
    first F.s w = none ↔ condition F w.length (code F w) :=
  (physical F ok w).trans (congruence F ok _ _)

theorem code_lt (F : Frame) (w : Word) : code F w < 2^w.length := by
  simpa only [code,bits,List.length_map] using F.decode_lt (bits w)

theorem code_injective (F : Frame) (ok : F.valid) {w z : Word}
    (len : w.length=z.length) (eq : code F w=code F z) : w=z := by
  have same := Frame.decode_injective ok (es:=bits w) (fs:=bits z)
    (by simp only [bits,List.length_map,len]) eq
  exact (word_back w).symm.trans ((congrArg (List.map asBool) same).trans (word_back z))

theorem code_total (F : Frame) (ok : F.valid) (n u : Nat) (hu : u<2^n) :
    ∃ w : Word, w.length=n ∧ code F w=u := by
  obtain ⟨es,len,e⟩ := F.decode_total ok n u
  rw [Nat.mod_eq_of_lt hu] at e
  refine ⟨es.map asBool,by simp [len],?_⟩
  rw [code,bits_back,e]

-- The uniqueness clause ranges over all length-n words, even before filtering.
theorem bijection (F : Frame) (ok : F.valid) (n u : Nat) :
    (u<2^n ∧ condition F n u) ↔
    ∃ w : Word, w.length=n ∧ first F.s w=none ∧ code F w=u ∧
      ∀ z : Word, z.length=n → code F z=u → z=w := by
  constructor
  · rintro ⟨hu,h⟩
    obtain ⟨w,len,e⟩ := code_total F ok n u hu
    refine ⟨w,len,(no_jump_iff F ok w).mpr (by rw [len,e]; exact h),e,?_⟩
    intro z l a
    exact code_injective F ok (l.trans len.symm) (a.trans e.symm)
  · rintro ⟨w,rfl,h,rfl,_⟩
    exact ⟨code_lt F w,(no_jump_iff F ok w).mp h⟩

private theorem word_len {w : Word} {n : Nat} (hw : w∈words n) : w.length=n := by
  have p := List.count_pos_iff.mpr hw
  rw [multiplicity] at p
  split at p <;> omega

private theorem range_count (u m : Nat) :
    (List.range m).count u = if u<m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.count_append, ih, List.count_cons]
    by_cases h : m=u
    · subst m; simp
    · simp [h,show (u<m+1) = (u<m) by apply propext; omega]

-- This checks multiplicity in the actual finite enumeration, not just its image.
theorem code_perm (F : Frame) (ok : F.valid) (n : Nat) :
    ((words n).map (code F)).Perm (List.range (2^n)) := by
  apply List.perm_iff_count.mpr
  intro u
  rw [range_count]
  by_cases hu : u<2^n
  · obtain ⟨w,len,e⟩ := code_total F ok n u hu
    rw [if_pos hu, ← show (words n).count w=1 by rw [multiplicity,if_pos len],
        List.count_eq_countP,List.countP_map,List.count_eq_countP]
    apply List.countP_congr
    intro z hz
    simp only [Function.comp_apply,beq_iff_eq]
    exact ⟨fun h => code_injective F ok ((word_len hz).trans len.symm) (h.trans e.symm),
      fun h => h.symm ▸ e⟩
  · rw [if_neg hu,List.count_eq_zero]
    intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact hu (by rw [← word_len hz]; exact code_lt F z)

def waiting (F : Frame) (n : Nat) : Nat :=
  (words n).countP (fun w => decide (first F.s w=none))

theorem count_eq (F : Frame) (ok : F.valid) (n : Nat) :
    waiting F n =
    ((List.range (2^n)).filter (fun u => decide (condition F n u))).length := by
  have eq := (code_perm F ok n).filter (fun u => decide (condition F n u))
  rw [← eq.length_eq, ← List.countP_eq_length_filter, List.countP_map]
  apply List.countP_congr
  intro w hw
  simp only [Function.comp_apply,decide_eq_true_eq]
  rw [no_jump_iff F ok,word_len hw]

theorem exact_count (F : Frame) (ok : F.valid) (hd : 0<F.s.d) (n : Nat) :
    waiting F n = if (2:Int)^min n (s F.s.d) ∣ F.s.B then 2^min n (s F.s.d) else 0 := by
  have odd : (F.a:Int)%2=1 := by have := ok.2.2.1; omega
  have nz : (3:Int)^F.s.d-1 ≠ 0 := by
    obtain ⟨q,hq,e⟩ := R370ValuationThree.odd_factor F.s.d hd
    rw [e]
    exact Int.mul_ne_zero (Int.pow_ne_zero (by decide : (2:Int)≠0)) (by omega : q≠0)
  have hv : R370ParityPrefix.v₂ ((3:Int)^F.s.d-1) = s F.s.d :=
    R370ValuationThree.valuation F.s.d hd
  rw [count_eq F ok]
  have solutions := odd_slope _ F.s.B (F.x:Int) (F.a:Int) nz odd n
  rw [hv] at solutions
  exact solutions

theorem count_bound (F : Frame) (ok : F.valid) (hd : 0<F.s.d) (n : Nat) :
    waiting F n ≤ 2^min n (s F.s.d) := by
  rw [exact_count F ok hd]
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

end R370FrameWait
