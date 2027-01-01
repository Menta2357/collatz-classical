import K2Pending112
import K2Golden149
import ShadowBurdaGenericGroup
import ShadowDyadicAdmissionExactV2
import PortNightLive
import CompressionDelta
namespace K2Cone108
open Net15
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

private theorem before {j : Nat} (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r)
    (retain : ¬R107Adaptive.Added135 j)
    (ng : ¬Fusion701Pruned.NeighborGuard j) (direct : ¬Base0Direct27.Direct j)
    (fav : ¬CollatzResidualBase0Rank0A11Favorable.Removed j) : WasPending j := by
  have hu : P53Three.U j := uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ⟨live, retain,
    (n 2048 51 (by decide)), (n 2048 1569 (by decide)), ?_⟩
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h

private theorem retain {b d : Nat} (t : Nat)
    (h : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) :
    ¬ R107Adaptive.Added135 (b+d*t) := by
  rintro ⟨z,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq,(R107Adaptive.rowSpec z).1,Nat.add_mod,Nat.mul_mod]
  rw [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by decide)

private theorem not85 {i : Nat} (h : i%2048≠85) : ¬Joint73_1107_85.Cut85 i := by
  rintro ⟨r, hr, u, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply h
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp


def mods : List (Nat×Nat) := [(2,0),(8192,8191),(32,15),(2048,1585),(196608,45),(128,103),(256,205),(512,343),(2048,443),(2048,797),(2048,1387),(2048,1431),(2048,1563),(2048,1917),(2048,683),(2048,1365),(1179648,771),(32,20),(128,35),(128,64),(512,16),(512,87),(512,93),(512,205),(512,256),(512,332),(512,483),(1024,31),(1024,61),(1024,96),(1024,259),(1024,260),(1024,290),(1024,488),(1024,503),(1024,731),(1024,752),(1024,967),(2048,855),(2048,973),(2048,1087),(2048,1251),(2048,1959),(2048,2015),(128,93),(2048,73),(2048,1107),(2048,85)]
def Guard (b : Nat) : Prop :=
  b<2048 ∧
  (∀ m r : Nat, (m,r)∈mods → b%Nat.gcd 2048 m≠r%Nat.gcd 2048 m) ∧
  (∀ m r : Nat, (m,r)∈masks → b%Nat.gcd 2048 m≠r%Nat.gcd 2048 m) ∧
  b%Nat.gcd 2048 R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd 2048 R107Adaptive.row.d

theorem avoid {b t m r : Nat} (h : Guard b) (mem : (m,r)∈mods) : (b+2048*t)%m≠r :=
  P53Three.affineAvoid (t:=t) (h.2.1 m r mem)

theorem live (b t : Nat) (hb : Guard b) (h3 : (b+2048*t)%3≠2) (h54 : (b+2048*t)%54≠9) (nd : ¬ Base0Direct27.Direct (b+2048*t)) :
    LiveNow (b+2048*t) := by
  have hn : ∀ m r, (m,r)∈masks → (b+2048*t)%m≠r := fun m r mem =>
    P53Three.affineAvoid (t:=t) (hb.2.2.1 m r mem)
  have hr' := retain (b:=b) (d:=2048) t hb.2.2.2
  have odd := avoid (t:=t) hb (m:=2) (r:=0) (by decide)
  have ha : FlexSafe (b+2048*t) := by
    refine ⟨by omega,odd,h3,?_,?_,?_,?_,?_,h54,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals exact avoid hb (by decide)
  have avo : ∀ m r, (m,r)∈mods → (b+2048*t)%m≠r := fun m r h => avoid hb h
  generalize eq : b+2048*t=i at *
  have old := before ha hn hr' (by
    rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · have h := avo 128 93 (by decide)
      rw [Nat.mul_assoc] at hc
      omega) nd (by
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank
    · have H := avo 2048 443 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 797 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 855 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 973 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1087 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1251 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1387 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1431 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1563 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1917 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 1959 (by decide)
      simp only [A11Favorable.a] at *
      omega
    · have H := avo 2048 2015 (by decide)
      simp only [A11Favorable.a] at *
      omega
    )
  refine ⟨⟨old,?_,?_⟩,?_⟩
  · rintro (p|p|p)
    · exact avo 2048 73 (by decide) p
    · exact avo 2048 1107 (by decide) (Phase1107GuardedCandidate.cut_phase _ p)
    · exact not85 (avo 2048 85 (by decide)) p
  · intro p
    exact avo 2048 1107 (by decide) (Phase1107AfterTriple.on1107 p)
  · rintro ⟨v,_,_,he⟩
    have H := avo 2048 1107 (by decide)
    unfold NineCRT.origin NineCRT.idx at he
    omega
def modCheck (b : Nat) (p : Nat×Nat) : Bool :=
  decide (b%Nat.gcd 2048 p.1 ≠ p.2%Nat.gcd 2048 p.1)
def liveCheck (b : Nat) : Bool :=
  decide (b<2048) &&
    mods.all (modCheck b) &&
    masks.all (modCheck b) &&
    decide (b%Nat.gcd 2048 R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd 2048 R107Adaptive.row.d)
theorem liveSound (b : Nat) (h : liveCheck b=true) : Guard b := by
  simp only [liveCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨lt,ma⟩,mb⟩,r⟩ := h
  refine ⟨of_decide_eq_true lt,?_,?_,of_decide_eq_true r⟩
  · intro m r mem
    exact of_decide_eq_true (List.all_eq_true.mp ma (m,r) mem)
  · intro m r mem
    exact of_decide_eq_true (List.all_eq_true.mp mb (m,r) mem)

open K2Period K2Origin112
open P53Balance (newRank)
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192
abbrev J := NexoMatch42.label NexoBase43.v
theorem bad (h c x : Nat) (e : x=2^h*c) (odd : c%2=1) (ph : (3^h*c)%4=3)
    (good : x%4=1 ∨ x%8=6 ∨ x%32=24) : False := by
  rcases (show h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ 4≤h by omega) with rfl|rfl|rfl|rfl|hh
  · norm_num at e ph; omega
  · norm_num at e ph; omega
  · norm_num at e ph; omega
  · norm_num at e ph; omega
  · have hd : 16 ∣ x := by
      rw [e]
      exact dvd_mul_of_dvd_left (show 2^4 ∣ 2^h from pow_dvd_pow _ hh) _
    omega
theorem residue (n x : Nat) (slope : (NexoMatch42.row n).1*2^64%Q=0)
    (offset : ((NexoMatch42.row n).1*14554241653716343095+(NexoMatch42.row n).2)%Q=x)
    (z : Nat) : J n z%Q=x := by
  unfold J NexoMatch42.label NexoBase43.v
  rw [Nat.mul_add,←Nat.mul_assoc, Nat.add_assoc, Nat.add_mod,offset,Nat.mul_mod,slope,
    Nat.zero_mul,Nat.zero_mod,Nat.zero_add,←offset,Nat.mod_mod]
theorem admission {j x : Nat} (e : j%Q=x) (ok: liveCheck (x%2048)=true)
    (tri: x%3≠2 ∧ x%54≠9) (nd: ¬Base0Direct27.Direct j) : LiveNow j := by
  have lift : ∀m:Nat,m∣Q→j%m=x%m := by intro m hm;rw [←Nat.mod_mod_of_dvd j hm,e]
  have h3 : j%3≠2 := by rw [lift 3 (by decide)]; exact tri.1
  have h54 : j%54≠9 := by rw [lift 54 (by decide)]; exact tri.2
  have form : j=x%2048+2048*(j/2048) := by rw [←lift 2048 (by decide),Nat.mod_add_div]
  generalize j/2048=t at form
  rw [form] at nd h3 h54 ⊢
  exact live _ _ (liveSound _ ok) h3 h54 nd
theorem alg (i a b u P R : Nat) (base:(9*i+7)*2^99=P*u+R)
    (lo :9*a*2^(99+1645)<P) (hi:(9*(b+1)*2^1645+7)*2^99<R) : NewDown i (a*u+b) := by
  have mul := Nat.mul_le_mul_right u (Nat.le_of_lt lo)
  rw [Nat.mul_right_comm (9*a) (2^(99+1645)) u, Nat.mul_assoc 9 a u] at mul
  have ub : newRank (a*u+b) ≤ 2^512*(2*(a*u+b)+1) := Nat.mul_le_mul_right _ (K2Band.cap _)
  have lb : 1*(2*i+1) ≤ newRank i :=
    Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights522)
  unfold NewDown
  omega
def Cost (n:Nat) := ∀z i, Root i z → NewDown i (J n z)
theorem cost (n : Nat) (lo :9*(NexoMatch42.row n).1*2^(99+1645)<NexoMatch42.C)
    (hi:(9*((NexoMatch42.row n).2+1)*2^1645+7)*2^99<NexoMatch42.D) : Cost n := by
  intro z i root
  apply alg i _ _ (NexoBase43.v z) _ _ _ lo hi
  unfold Root at root
  rw [root,←Nat.pow_add,←NexoBase43.base]
  congr 1
  unfold K2Period.exp
  have hb : m0≥5335 := by decide +kernel
  omega
def Conditional (n:Nat) := ∀ (C:Nat→Prop), (∀i,C i→i%2048=1137) →
    CentralBridge.Rest (fun j => K2Golden149.Updated j ∨ C j) →
    ∀i z,Root i z→Below C i → Transfer (J n z)
theorem give (n : Nat) (adm:∀z, LiveNow (J n z) ∧ ¬K17FirstTwo.Candidate (J n z))
    (pr:Cost n) : Conditional n := by
  intro C hc rem i z root ih
  have old : K2Gate.Extra C := by
    intro j lj off
    by_cases a : K2Golden149.Added j
    · exact K2Golden149.pay j a
    · exact rem j lj (fun u => u.elim (fun q => q.elim (fun p => off (.inl p)) a) (fun c => off (.inr c)))
  apply K2Band.cone C hc old i ih _ (adm z).1 (adm z).2
  have hd := pr z i root
  unfold NewDown at hd
  omega

theorem nd108 (j : Nat) (hj : j%65536=31571) : ¬Base0Direct27.Direct j := by
  rintro ⟨s,rev,h,c,pre,entry,odd',ph⟩
  apply bad h c (s+1) entry odd' ph
  clear entry odd' ph
  left
  cases pre <;> omega
theorem fresh108 (z : Nat) : LiveNow (J 108 z) ∧ ¬K17FirstTwo.Candidate (J 108 z) := by
  have e := residue 108 295158045632981728083 (by decide +kernel) (by decide +kernel) z
  have r : J 108 z%65536=31571 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ Q),e]
  refine ⟨admission e (by decide +kernel) (by decide +kernel) (nd108 _ r),K2Fine.fresh _ ?_⟩
  unfold K2Fine.Fine
  rw [e]
  decide +kernel
theorem price108 : Cost 108 := cost 108 (by decide +kernel) (by decide +kernel)
theorem pay108 : Conditional 108 := give 108 fresh108 price108
end K2Cone108
