import Q81R5DoubleRun
import Nexo701Primero
namespace CollatzCharacterBridge.Q81R5Label170
open Q81R5Historical
open Nexo701Primero (F run)

private theorem run_add (p q x : Nat) : run (p+q) x=run q (run p x) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.add_succ, run, ih, run]

private theorem dyadic (r y : Nat) : run r (2^r*y)=y := by
  induction r with
  | zero => simp [run]
  | succ r ih =>
    rw [show r+1=1+r by omega,run_add]
    have first : run 1 (2^(r+1)*y)=2^r*y := by
      change F (2^(r+1)*y)=_
      rw [Nat.pow_succ]
      simp only [F, show 2^r*2*y=2*(2^r*y) by ac_rfl]
      simp
    rw [show 1+r=r+1 by omega,first,ih]

theorem physical_clock {x returns clock y : Nat} (p : A2Header.Physical x returns clock y) :
    run clock x=y := by
  induction p with
  | refl => rfl
  | @edge x a y hx ho hy yo ha hf =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    change run (r+1) x=y
    rw [show r+1=1+r by omega,run_add]
    have first : run 1 x=2^r*y := by
      change F x=_
      unfold F
      rw [if_neg (by omega),hf,Nat.pow_succ]
      rw [show 2^r*2*y=2*(2^r*y) by ac_rfl]
      simp
    rw [first,dyadic]
  | append _ _ ihp ihq => rw [run_add,ihp,ihq]

def s (j : Nat) := 1986+5184*j
def seed (j : Nat) := N (Q81R5DoubleRun.k (s j))
def target (j : Nat) := 34989238237521882427435821405240790231798103968128629+91297581665113611259115979754590511595360241199911147*j
theorem parameter (j : Nat) : Q81R5DoubleRun.k (s j)=66663804929+173946175488*j := by
  unfold Q81R5DoubleRun.k s
  omega
theorem prefixClock (j : Nat) : run 163 (seed j)=Q81R5DoubleRun.Z (s j) :=
  physical_clock (Q81R5DoubleRun.whole (s j)).physical

theorem suffix (j : Nat) : run 7 (Q81R5DoubleRun.Z (s j))=target j := by
  have start : Q81R5DoubleRun.Z (s j)=55291635733367912971750433825565693205804411208894621+144272721643636323965022782822068956595137171278871936*j := by unfold Q81R5DoubleRun.Z s; omega
  have e0 : F (55291635733367912971750433825565693205804411208894621+144272721643636323965022782822068956595137171278871936*j)=82937453600051869457625650738348539808706616813341932+216409082465454485947534174233103434892705756918307904*j := by unfold F; split <;> omega
  have e1 : F (82937453600051869457625650738348539808706616813341932+216409082465454485947534174233103434892705756918307904*j)=41468726800025934728812825369174269904353308406670966+108204541232727242973767087116551717446352878459153952*j := by unfold F; split <;> omega
  have e2 : F (41468726800025934728812825369174269904353308406670966+108204541232727242973767087116551717446352878459153952*j)=20734363400012967364406412684587134952176654203335483+54102270616363621486883543558275858723176439229576976*j := by unfold F; split <;> omega
  have e3 : F (20734363400012967364406412684587134952176654203335483+54102270616363621486883543558275858723176439229576976*j)=31101545100019451046609619026880702428264981305003225+81153405924545432230325315337413788084764658844365464*j := by unfold F; split <;> omega
  have e4 : F (31101545100019451046609619026880702428264981305003225+81153405924545432230325315337413788084764658844365464*j)=46652317650029176569914428540321053642397471957504838+121730108886818148345487973006120682127146988266548196*j := by unfold F; split <;> omega
  have e5 : F (46652317650029176569914428540321053642397471957504838+121730108886818148345487973006120682127146988266548196*j)=23326158825014588284957214270160526821198735978752419+60865054443409074172743986503060341063573494133274098*j := by unfold F; split <;> omega
  have e6 : F (23326158825014588284957214270160526821198735978752419+60865054443409074172743986503060341063573494133274098*j)=34989238237521882427435821405240790231798103968128629+91297581665113611259115979754590511595360241199911147*j := by unfold F; split <;> omega
  rw [start]
  simpa only [run,e0,e1,e2,e3,e4,e5,e6,target]

theorem endpoint (j : Nat) : run 170 (seed j)=target j := by
  rw [show (170 : Nat)=163+7 by decide,run_add,prefixClock,suffix]

theorem labelled (j : Nat) :
    0<run 170 (seed j) ∧ run 170 (seed j)<seed j ∧
    seed j%81=20 ∧ (run 170 (seed j))%81=20 ∧
    2^170*run 170 (seed j)=3^107*seed j+13631847225826438640719713554275280654072859790215419 ∧
    seed j-run 170 (seed j)=11468653252998218250303916955657926932219641945042442+
      29925210141660800388370455010228867186981427644690197*j := by
  rw [endpoint]
  unfold seed target N
  rw [parameter]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega
end CollatzCharacterBridge.Q81R5Label170

