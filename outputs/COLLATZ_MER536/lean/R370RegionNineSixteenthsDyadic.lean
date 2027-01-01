import R370AffineCertificate
import R370RegionNineSixteenths
namespace R370RegionNineSixteenthsDyadic
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370AffineCertificate R370RegionNineSixteenths
open TerrasClock (orbit)
open K2Delayed (affine slope)

structure RegionRow where
  idx : A
  s : Nat
  t : Nat
  deriving Repr

def goodRegion (r : RegionRow) : Prop :=
  (ax r.idx).step%2^r.s=0 ∧ (ay r.idx).step%2^r.t=0 ∧
  0<orbit (ax r.idx).base r.s ∧ 0<orbit (ay r.idx).base r.t ∧
  9*(orbit (ax r.idx).base r.s+1)≤16*r.idx.base ∧
  9*(orbit (ay r.idx).base r.t+1)≤16*r.idx.base ∧
  9*slope (ax r.idx).base (ax r.idx).step r.s≤16*r.idx.step ∧
  9*slope (ay r.idx).base (ay r.idx).step r.t≤16*r.idx.step

instance goodRegionDecidable (r : RegionRow) : Decidable (goodRegion r) := by
  unfold goodRegion
  infer_instance

theorem region_excludes (r : RegionRow) (v : Nat) (h : goodRegion r)
    (ih : ∀ j<eval r.idx v,¬Hard j) : ¬Hard (eval r.idx v) := by
  rcases h with ⟨hx,hy,hxp,hyp,hxb,hyb,hxs,hys⟩
  have ex : orbit (X (eval r.idx v)) r.s =
      orbit (ax r.idx).base r.s+slope (ax r.idx).base (ax r.idx).step r.s*v := by
    rw [←eval_ax]
    exact affine _ _ _ _ hx
  have ey : orbit (Y (eval r.idx v)) r.t =
      orbit (ay r.idx).base r.t+slope (ay r.idx).base (ay r.idx).step r.t*v := by
    rw [←eval_ay]
    exact affine _ _ _ _ hy
  apply exclude_by_regionNineSixteenths _ r.s r.t ih
  · rw [ex];omega
  · rw [ey];omega
  · rw [ex];unfold eval
    have hm := Nat.mul_le_mul_right v hxs
    nlinarith
  · rw [ey];unfold eval
    have hm := Nat.mul_le_mul_right v hys
    nlinarith


def goodBank : List RegionRow → Prop
  | [] => True
  | r::rs => goodRegion r ∧ goodBank rs
instance goodBankDecidable (rs : List RegionRow) : Decidable (goodBank rs) := by
  induction rs with
  | nil => unfold goodBank;infer_instance
  | cons r rs ih => unfold goodBank;letI := ih;infer_instance
theorem bank_mem (r : RegionRow) (rs : List RegionRow) (mem : r∈rs) (good : goodBank rs) : goodRegion r := by
  induction rs with
  | nil => simp at mem
  | cons a rs ih =>
    rcases good with ⟨ha,hs⟩
    rcases List.mem_cons.mp mem with e|m
    · subst r;exact ha
    · exact ih m hs
theorem bank_excludes (r : RegionRow) (rs : List RegionRow) (mem : r∈rs) (h : goodBank rs) (v : Nat)
    (ih : ∀j<eval r.idx v,¬Hard j) : ¬Hard (eval r.idx v) :=
  region_excludes r v (bank_mem r rs mem h) ih
#print axioms bank_excludes
end R370RegionNineSixteenthsDyadic
