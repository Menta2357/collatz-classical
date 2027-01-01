import R370RegionNineSixteenthsDyadic
import R370XArmDyadicPredecessor
namespace R370RegionNineSixteenthsYOnly
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370AffineCertificate R370RegionNineSixteenths R370XArmDyadicPredecessor
open TerrasClock (orbit)
open K2Delayed (affine slope)
set_option maxHeartbeats 1500000

structure YRow where
  idx : A
  t : Nat
  deriving Repr

def goodRow (r : YRow) : Prop :=
  (ay r.idx).step%2^r.t=0 ∧
  0<orbit (ay r.idx).base r.t ∧
  9*(orbit (ay r.idx).base r.t+1)≤16*r.idx.base ∧
  9*slope (ay r.idx).base (ay r.idx).step r.t≤16*r.idx.step

instance goodRowDecidable (r : YRow) : Decidable (goodRow r) := by
  unfold goodRow
  infer_instance

theorem armY (r : YRow) (v : Nat) (h : goodRow r)
    (ih : ∀j<eval r.idx v,¬Hard j) : Converges (Y (eval r.idx v)) := by
  rcases h with ⟨hy,hyp,hyb,hys⟩
  have ey : orbit (Y (eval r.idx v)) r.t =
      orbit (ay r.idx).base r.t+slope (ay r.idx).base (ay r.idx).step r.t*v := by
    rw [←eval_ay]
    exact affine _ _ _ _ hy
  apply (converges_shift (Y (eval r.idx v)) r.t).mp
  apply regionNineSixteenths _ ih
  · rw [ey];omega
  · rw [ey];unfold eval
    have hm := Nat.mul_le_mul_right v hys
    nlinarith

theorem arms_exclude (i : Nat) (x : Converges (X i)) (y : Converges (Y i)) : ¬Hard i := by
  intro bad
  obtain ⟨a,ea⟩ := x
  obtain ⟨b,eb⟩ := y
  exact bad ⟨a,b,ea.trans eb.symm⟩

theorem fourGuard (i : Nat) (h : i%27=23 ∨ i%27=18 ∨ i%27=2 ∨ i%27=21)
    (sm : ∀j<i,¬Hard j) : Converges (X i) := by
  have e := Nat.mod_add_div i 27
  rcases h with h | h | h | h
  · rw [show i=23+27*(i/27) by omega] at sm ⊢
    exact guard23 _ sm
  · rw [show i=18+27*(i/27) by omega] at sm ⊢
    exact guard18 _ sm
  · rw [show i=2+27*(i/27) by omega] at sm ⊢
    exact guard2 _ sm
  · rw [show i=21+27*(i/27) by omega] at sm ⊢
    exact guard21 _ sm

def goodBank : List YRow → Prop
  | [] => True
  | r::rs => goodRow r ∧ goodBank rs
instance goodBankDecidable (rs : List YRow) : Decidable (goodBank rs) := by
  induction rs with
  | nil => unfold goodBank;infer_instance
  | cons r rs ih => unfold goodBank;letI := ih;infer_instance

theorem bank_mem (r : YRow) (rs : List YRow) (mem : r∈rs) (good : goodBank rs) : goodRow r := by
  induction rs with
  | nil => simp at mem
  | cons a rs ih =>
    rcases good with ⟨ha,hs⟩
    rcases List.mem_cons.mp mem with e|m
    · subst r;exact ha
    · exact ih m hs

theorem bank_excludes (r : YRow) (rs : List YRow) (mem : r∈rs) (h : goodBank rs) (v : Nat)
    (guard : eval r.idx v%27=23 ∨ eval r.idx v%27=18 ∨ eval r.idx v%27=2 ∨ eval r.idx v%27=21)
    (ih : ∀j<eval r.idx v,¬Hard j) : ¬Hard (eval r.idx v) :=
  arms_exclude _ (fourGuard _ guard ih) (armY r v (bank_mem r rs mem h) ih)

theorem append_good (a b : List YRow) (ha : goodBank a) (hb : goodBank b) : goodBank (a++b) := by
  induction a with
  | nil => exact hb
  | cons r rs ind => exact ⟨ha.1,ind ha.2⟩
end R370RegionNineSixteenthsYOnly
