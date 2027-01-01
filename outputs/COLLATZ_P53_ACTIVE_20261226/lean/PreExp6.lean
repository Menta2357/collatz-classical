import PreExp7
namespace PreExp6
open Mask167
open RankedUnion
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
set_option maxHeartbeats 800000000
set_option maxRecDepth 16384







def org (t : Nat) := 3029143984133622507687+6058287395472553279488*t
def R (t : Nat) := 6078833304265661917+12157665459056928801*t
def Guard (t : Nat) := ∃ w, t=3+128*w
theorem disjoint (t : Nat) (g : Guard t) : ¬PreExp7.Guard t ∧ ¬PreExp18.Guard t ∧ ¬RBridge18.Guard t := by
  obtain ⟨w,rfl⟩ := g
  constructor
  · rintro ⟨v,e⟩
    omega
  constructor
  · rintro ⟨v,e⟩
    omega
  · intro h
    rcases h with h|h|h|h <;> obtain ⟨s,n,d,e,_⟩ := h <;> unfold RBridge18.R at e <;> omega
theorem height (t : Nat) : Guard t ↔ R t % 128 = 64 := by
  unfold Guard R
  constructor
  · rintro ⟨w,rfl⟩
    omega
  · intro h
    exact ⟨t/128,by omega⟩
def Extra (i : Nat) := ∃ t, i=org t ∧ Guard t
def Candidate (i : Nat) := PreExp7.Candidate i ∨ Extra i
def Union (i : Nat) := PreExp7.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,rfl,_⟩
  · exact PreExp7.residue old
  · unfold org; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (1,1) p)
    (price : AutoRank.check weights522 ⟨3029143984133622507687,6058287395472553279488,p.a,p.d⟩ = true)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi _
  subst i
  apply get _ l o out
  rw [show org t = 3029143984133622507687+6058287395472553279488*t by rfl]
  exact AutoRank.sound weights522 ⟨3029143984133622507687,6058287395472553279488,p.a,p.d⟩ price t




def firstJ : Prog := ⟨8423789842351573203,16847578091810193408⟩
def lastJ : Prog := ⟨85290872153809678773,170581728179578208256⟩
def orig : Prog := ⟨3029143984133622507687,6058287395472553279488⟩
def mid : Prog := ⟨2026277768088553976,4052555153018976267⟩
theorem books (t : Nat) :
    TerrasClock.orbit ((yp firstJ).at t) 29 = mid.at t ∧
    TerrasClock.orbit ((xp lastJ).at t) 26 = mid.at t ∧
    (1+2*t < mid.at t ∧ mid.at t < 164128486283585927639+218837978263024718418*t) := by
  refine ⟨meet_sound (yp firstJ) 29 mid 0 (by decide +kernel) t,
    meet_sound (xp lastJ) 26 mid 0 (by decide +kernel) t,?_⟩
  dsimp [mid,Prog.at]
  omega
def auxI : Prog := ⟨3773857543538057819869,138015359728109104398336⟩
theorem formula (w : Nat) : 387420489 * auxI.at w + 10431245819 = 34359738368 * R (3+128*w) := by
  dsimp [auxI,Prog.at,R]
  omega
theorem bridge (t : Nat) (g : Guard t) (get : Get (org t)) :
    Converges (9*R t+2) → Converges (R t) := by
  obtain ⟨w,rfl⟩ := g
  have ii : Transfer (auxI.at w) := by
    apply Var167.port (r:=(49,64)) (p:=auxI) (w:=w) (by decide +kernel)
    intro i l o hi _
    subst i
    apply get _ l o
    · intro h
      have hh := residue h
      dsimp [Prog.at,auxI] at hh
      omega
    · rw [show org (3+128*w)=21204006170551282346151+775460786620486819774464*w by unfold org; omega]
      exact AutoRank.sound weights522 ⟨21204006170551282346151,775460786620486819774464,auxI.a,auxI.d⟩ (by decide +kernel) w
  have left := shift_meet ⟨382966467132928034882,14005630608833581978752⟩ 6 (xp auxI) 41 (by decide +kernel) w
  have right := shift_meet (yp auxI) 35 ⟨42551829681436448320,1556181178759286886528⟩ 0 (by decide +kernel) w
  rw [xp_at] at left
  rw [yp_at] at right
  dsimp [Prog.at] at left right
  rw [show 9*R (3+128*w)+2=382966467132928034882+14005630608833581978752*w by unfold R; omega,
      show R (3+128*w)=42551829681436448320+1556181178759286886528*w by unfold R; omega]
  exact fun h => right (ii (left h))
theorem route (t : Nat) (g : Guard t) (get : Get (org t)) : Transfer (org t) := by
  have jo : ¬Union (firstJ.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,firstJ] at hh
    omega
  have lo : ¬Union (lastJ.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,lastJ] at hh
    omega
  have jj := pay (p:=firstJ) (by decide +kernel) (by decide +kernel) jo get
  have ll := pay (p:=lastJ) (by decide +kernel) (by decide +kernel) lo get
  have a := shift_meet (xp orig) 47 ⟨54709499738390957255,109418989131512359209⟩ 0 (by decide +kernel) t
  have r := shift_meet ⟨6078833304265661917,12157665459056928801⟩ 0 (xp firstJ) 29 (by decide +kernel) t
  have b := shift_meet (yp firstJ) 29 (xp lastJ) 26 (by decide +kernel) t
  have c := shift_meet (yp lastJ) 26 (yp orig) 47 (by decide +kernel) t
  rw [xp_at] at a r
  rw [show (⟨54709499738390957255,109418989131512359209⟩ : Prog).at t = 9*R t+2 by dsimp [Prog.at,R]; omega] at a
  rw [yp_at,xp_at] at b
  rw [yp_at,yp_at] at c
  rw [show org t = orig.at t by rfl]
  exact fun h => c (ll (b (jj (r (bridge t g get (a h))))))
theorem priced (t : Nat) (g : Guard t) (ih : Below (org t)) : Transfer (org t) :=
  route t g (fun i l _ _ d => ih i l d)

theorem fresh (t : Nat) : LiveNow (org t) := by
  have f := (LR167.fresh (2+81*(262144+524288*t))).1
  rw [show LR167.a (2+81*(262144+524288*t)) = org t by dsimp [org,LR167.a]; omega] at f
  exact f
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬PreExp7.Candidate i ∧ Candidate i) ↔
    (Extra i ∧ ¬PreExp7.Candidate i) := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact ⟨c,out⟩
  · rintro ⟨⟨w,rfl,g⟩,out⟩
    exact ⟨fresh w,out,.inr ⟨w,rfl,g⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))))))))))))))))))))))
  · intro f
    apply PreExp7.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,rfl,g⟩ := h
      apply route w g
      intro j live old out _
      apply f j live
      rintro ((((((((((((((((((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)|ff)|gg)|ii)|kk)|mm)|nn)|rr)|ss)|tt)|uu)|vv)|ww)|xx)|yy)|zz)|six)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x))))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y)))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z))))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr g)))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr s))))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr a)))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr b))))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr cc)))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr dd))))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ee)))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ff))))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr gg)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ii))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr kk)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr mm))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr nn)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr rr))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ss)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr tt))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr uu)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr vv))))))
      · exact out (.inl (.inl (.inl (.inl (.inr ww)))))
      · exact out (.inl (.inl (.inl (.inr xx))))
      · exact out (.inl (.inl (.inr yy)))
      · exact out (.inl (.inr zz))
      · exact out (.inr six)
    · exact f i l (fun z => z.elim o h)





end PreExp6
