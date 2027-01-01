import MemoryFork
import PrefixBank
import ComponentBridge
import Gap
import Farey
import Contact52
import FirstDeficit

namespace MCycle
open TerrasClock (orbit orbit_add oddCount)
open CollatzCharacterBridge.CoberturaInverted
open R370GlobalLeastHard (Hard)
open CollatzCharacterBridge.R370RegionNineSixteenthsShort (oddRun_endpoint)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

structure First (i m : Nat) : Prop where
  hm : 4 ≤ m
  phase : m%6=4
  entry : 9*i+7=2^m
  small : ∀ j < i, ¬Hard j
  bad : Hard i

theorem noY {i m : Nat} (H : First i m) : ¬Converges (Y i) := by
  rintro ⟨b,hb⟩
  obtain ⟨a,ha⟩ := R370MersenneSecondAnchor.xConverges i m
    (Nat.le_trans (by decide) H.hm) H.entry
  exact H.bad ⟨a,b,ha.trans hb.symm⟩

theorem notPaid {i m b : Nat} (H : First i m) (mem : same (Y i) b) :
    ¬ MemoryRecord.finish i b := by
  rintro stop
  obtain ⟨s,t,e⟩ := mem
  have terminal : Converges b := by
    rcases stop with one|low
    · exact ⟨0,one⟩
    · exact MersenneFreeBridge.region H.small _ low
  have moved := (converges_shift b s).mpr terminal
  rw [e] at moved
  exact noY H ((converges_shift _ t).mp moved)

theorem initial {i m : Nat} (entry : 9*i+7=2^m) :
    orbit (Y i) m = 3^(m+1)-1 := by
  have h := oddRun_endpoint (x:=Y i) (a:=m) (m:=3) (by unfold Y; omega)
  rw [Nat.pow_succ]
  omega

theorem threshold {i m : Nat} (H : First i m) : 1024 ≤ m := by
  apply Nat.le_of_not_gt
  intro small
  have ok := finite H.hm H.phase small
  unfold checked at ok
  have eq : (2^m-7)/9=i := by have := H.entry; omega
  rw [eq,← initial H.entry] at ok
  obtain ⟨d,_,paid⟩ := untilPaid_sound ok
  exact notPaid H ⟨0,m+d,by rw [orbit_add]; rfl⟩ paid

theorem large {i m b : Nat} (H : First i m) (gt : 16*i < 9*(b+1)) : B ≤ b := by
  have h : 2^1024 ≤ 2^m := Nat.pow_le_pow_right (by decide) (threshold H)
  have := H.entry
  have eq : (2:Nat)^1024 = 8*B := by decide +kernel
  omega

theorem window {i m : Nat} (H : First i m) :
    ∃ b, MemberMin (Y i) b ∧ B ≤ b ∧ 16*i < 9*(b+1) ∧ b ≤ 16*i+11 ∧ survive b := by
  obtain ⟨b,least⟩ := componentExists (Y i) (by unfold Y; omega)
  have off := notPaid H least.2.1
  unfold MemoryRecord.finish at off
  have pos := least.1
  have price : 16*i < 9*(b+1) := by omega
  exact ⟨b,least,large H price,price,componentFilter least (by omega)⟩

/-- The gap bound applies to every repetition, not only to a chosen period. -/
theorem period {i m s t : Nat} (H : First i m) (lt : s<t)
    (eq : orbit (Y i) s=orbit (Y i) t) :
    ad+cd ≤ t-s ∧ ∃ u, s≤u ∧ an+cn ≤ oddCount (orbit (Y i) u) (t-s) := by
  obtain ⟨u,le,crit⟩ := MemoryRecord.suffix H.hm H.phase H.entry H.small H.bad s
  have loop : orbit (orbit (Y i) u) (t-s)=orbit (Y i) u := by
    rw [←orbit_add, show u+(t-s)=t+(u-s) by omega,orbit_add,←eq,←orbit_add]
    exact congrArg (orbit (Y i)) (by omega)
  have limits := return_limit determinant lowerGap upperGap bpos
    (large H crit.1) crit.2.2.1 (by omega : 0<t-s) loop
  exact ⟨limits.1,u,le,limits.2⟩

theorem exponentCut {i m : Nat} (hm : 4 ≤ m) (phase : m%6=4) (entry : 9*i+7=2^m)
    (small : ∀ j < i, ¬Hard j) (lt : m < 1024) : ¬Hard i :=
  fun bad => (Nat.not_lt_of_ge (threshold ⟨hm,phase,entry,small,bad⟩)) lt

theorem noShortLoop {i m s t : Nat} (H : First i m) (lt : s<t) (short : t-s<ad+cd) :
    orbit (Y i) s ≠ orbit (Y i) t :=
  fun eq => (Nat.not_lt_of_ge (period H lt eq).1) short

theorem thresholdDigits : 93626*10^149 < ad+cd ∧ 59071*10^149 < an+cn := by decide +kernel

/-- If no repetition occurs, arbitrarily high suffix minima have an excess
    on all their prefixes for every separately supplied strict ratio test. -/
theorem escape {i m : Nat} (H : First i m)
    (nr : ∀ s t, s<t → orbit (Y i) s ≠ orbit (Y i) t) (cut : Nat) :
    ∃ u, cut < orbit (Y i) u ∧ MemoryRecord.Critical i (orbit (Y i) u) ∧
      (∀ n, 0<n → an*n < ad*oddCount (orbit (Y i) u) n) ∧
      ∀ a d b, 0<b → b ≤ orbit (Y i) u → (3*b+1)^a < 2^d*b^a →
        ∀ n, 0<n → a*n < d*oddCount (orbit (Y i) u) n := by
  have rep : ¬∃ s t, s<t ∧ orbit (Y i) s=orbit (Y i) t := by
    rintro ⟨s,t,lt,e⟩
    exact nr s t lt e
  obtain ⟨s,high⟩ := (MemoryRecord.above_or_repeat (v:=Y i) cut).resolve_left rep
  obtain ⟨u,le,crit⟩ := MemoryRecord.suffix H.hm H.phase H.entry H.small H.bad s
  refine ⟨u,high u le,crit,?_,?_⟩
  · exact fun _ pos => MemoryRecord.ratio bpos (large H crit.1) pos
      (fun j _ => crit.2.2.1 j) lowerGap
  · exact fun _ _ _ pos ge bound _ npos => MemoryRecord.ratio pos ge npos
      (fun j _ => crit.2.2.1 j) bound

theorem direct52 : ¬Hard 500399958596721 :=
  fun h => h ⟨52,542,contact52.1.trans contact52.2.symm⟩
end MCycle
