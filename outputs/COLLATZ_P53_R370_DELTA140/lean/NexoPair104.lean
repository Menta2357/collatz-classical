import NexoBridge78
import K2Admit1137
import K2Admit101
import NexoWall58
namespace NexoPair104
open NexoRest51 NexoCorridor50 K2Origin112
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open NexoBridge78 (meet eqb)
open K2Admit101 (Q16)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192
def M : Nat := 81*2^28
def ok (r n a b c d s t l h v u : Nat) := decide (
  n<M ∧ n%81=r ∧ (9*n+7)%2^28=0 ∧
  Q16 ∣ a*27 ∧ Q16 ∣ c*27 ∧
  a≤378341*M ∧ b≤378341*(n+1) ∧ c≤378341*M ∧ d≤378341*(n+1) ∧
  eqb (3*M) (X n) (3*a) (X b) s t=true ∧
  eqb (27*a) (Y b) (3*c) (X d) l h=true ∧
  eqb (27*M) (Y n) (27*c) (Y d) u v=true)
theorem form (j n : Nat) (small : n<M) (r : j%81=n%81)
    (dj : 2^28 ∣ 9*j+7) (dn : (9*n+7)%2^28=0) : j=M*(j/M)+n := by
  have d : 2^28 ∣ 9*j+7 := dvd_trans (by decide +kernel : 2^28 ∣ 2^28) dj
  have m := Nat.mod_eq_zero_of_dvd d
  have e : Nat.ModEq (2^28) (9*j+7) (9*n+7) := m.trans dn.symm
  have g : Nat.ModEq (2^28) (9*j) (9*n) := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 7) e
  have f : Nat.ModEq (2^28) j n := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd (2^28) 9 = 1) g
  have p : j%M=n%M := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 81 (2^28))).mp ⟨r,f⟩
  rw [Nat.mod_eq_of_lt small] at p
  exact (Nat.div_add_mod j M).symm.trans (congrArg (M*(j/M)+·) p)
def Admit (x y : Nat) := ∀ j k : Nat, j%Q16=x → k%Q16=y →
  (LiveNow j ∧ ¬K17FirstTwo.Candidate j) ∧ (LiveNow k ∧ ¬K17FirstTwo.Candidate k)
def Pair (j : Nat) := ∃ x y, LiveNow x ∧ ¬K17FirstTwo.Candidate x ∧ LiveNow y ∧
  ¬K17FirstTwo.Candidate y ∧ x≤378341*(j+1) ∧ y≤378341*(j+1) ∧
  (Transfer x → Transfer y → Transfer j)
def Paid (r : Nat) := ∀ j, 2^28 ∣ 9*j+7 → j%81=r → Pair j
theorem bound (a b n q : Nat) (ha : a≤378341*M) (hb : b≤378341*(n+1)) :
    a*q+b≤378341*(M*q+n+1) := by
  have e := Nat.mul_le_mul_right q ha
  rw [Nat.mul_assoc] at e
  omega
theorem periodic (a b q : Nat) (h : Q16 ∣ a*27) :
    (a*q+b)%Q16=(a*(q%27)+b)%Q16 := by
  have E : a*q+b=a*(q%27)+b+a*27*(q/27) := by
    calc
      _ = a*(q%27+27*(q/27))+b := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [E, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h (q/27)), add_zero,Nat.mod_mod]
def extraRows : List (Nat × Nat × Nat × Nat) :=
  [(65,0,1326091,1769467),(65,0,736267,1769467),(65,0,146443,1769467)]
theorem good : extraRows.all K2Admit101.both=true := by decide +kernel
theorem admit (r x y : Nat) (mem : (r,0,x,y) ∈ extraRows ++ K2Admit101.rows)
    (j k : Nat) (e : j%Q16=x) (f : k%Q16=y) :
    (LiveNow j ∧ ¬K17FirstTwo.Candidate j) ∧ (LiveNow k ∧ ¬K17FirstTwo.Candidate k) := by
  rcases List.mem_append.mp mem with a|b
  · have h := List.all_eq_true.mp good _ a
    simp only [K2Admit101.both,Bool.and_eq_true] at h
    exact ⟨K2Admit101.component x h.1 j e,K2Admit101.component y h.2 k f⟩
  · exact K2Admit101.admitRows r 0 x y b j k e f
def check (r a b c d : Nat) := (List.range 27).all fun z =>
  decide ((r,0,(a*z+b)%Q16,(c*z+d)%Q16) ∈ extraRows ++ K2Admit101.rows)
theorem give (r n a b c d s t l h v u : Nat)
    (test : ok r n a b c d s t l h v u=true) (adm : check r a b c d=true) : Paid r := by
  unfold ok at test
  obtain ⟨small,rr,dn,ma,mc,ha,hb,hc,hd,ex,em,ey⟩ := of_decide_eq_true test
  intro j dv res
  let q := j/M
  have eq : j=M*q+n := form _ _ small (res.trans rr.symm) dv dn
  unfold check at adm
  have mem := of_decide_eq_true (List.all_eq_true.mp adm (q%27) (List.mem_range.mpr (Nat.mod_lt q (by decide))))
  obtain ⟨⟨la,oa⟩,lc,oc⟩ := admit r _ _ mem _ _ (periodic a b q ma) (periodic c d q mc)
  refine ⟨a*q+b,c*q+d,la,oa,lc,oc,?_,?_,?_⟩
  · rw [eq]; exact bound a b n q ha hb
  · rw [eq]; exact bound c d n q hc hd
  intro p k
  have xx := meet _ _ _ _ _ _ q ex
  have mm := meet _ _ _ _ _ _ q em
  have yy := meet _ _ _ _ _ _ q ey
  have Xeq (w r : Nat) : X r + 3*w*q=X (w*q+r) := by unfold X;ring
  have Yeq (w r : Nat) : Y r + 27*w*q=Y (w*q+r) := by unfold Y;ring
  rw [Xeq,Xeq] at xx
  rw [Yeq,Xeq] at mm
  rw [Yeq,Yeq] at yy
  rw [eq]
  exact fun hx => yy.mpr (k (mm.mp (p (xx.mp hx))))
def rows : List Nat := [2, 5, 8, 9, 11, 14, 17, 20, 23, 26, 29, 32, 35, 36, 38, 41, 44, 47, 50, 53, 56, 59, 62, 63, 65, 68, 71, 74, 77, 80]
theorem paid2 : Paid 2 := give 2 12914728049 6597069766656 3918424154953 28179280429056 16737487552507 1 14 9 0 10 6 (by decide +kernel) (by decide +kernel)
theorem paid5 : Paid 5 := give 5 1640438897 39582418599936 2986327877905 28179280429056 2126008811515 1 15 23 13 10 6 (by decide +kernel) (by decide +kernel)
theorem paid8 : Paid 8 := give 8 12109421681 3710851743744 2066674633689 63403380965376 35311073624059 1 10 11 4 10 8 (by decide +kernel) (by decide +kernel)
theorem paid9 : Paid 9 := give 9 1103567985 6597069766656 334830701461 42268920643584 2145336164347 1 14 14 4 10 7 (by decide +kernel) (by decide +kernel)
theorem paid11 : Paid 11 := give 11 835132529 105553116266496 4054166331211 28179280429056 1082331758587 1 18 26 13 10 6 (by decide +kernel) (by decide +kernel)
theorem paid14 : Paid 14 := give 14 11304115313 52776558133248 27438018563089 8349416423424 4340780280487 1 17 24 15 11 4 (by decide +kernel) (by decide +kernel)
theorem paid17 : Paid 17 := give 17 29826161 3298534883328 4524739207 8349416423424 11453246119 1 13 5 0 11 4 (by decide +kernel) (by decide +kernel)
theorem paid20 : Paid 20 := give 20 10498808945 6597069766656 3185416403101 8349416423424 4031542635175 1 14 6 0 11 4 (by decide +kernel) (by decide +kernel)
theorem paid23 : Paid 23 := give 23 20967791729 3710851743744 3578503121881 63403380965376 61142080684027 1 10 11 4 10 8 (by decide +kernel) (by decide +kernel)
theorem paid26 : Paid 26 := give 26 9693502577 19791209299968 8823241457457 18786186952704 8375186227195 1 14 15 7 10 5 (by decide +kernel) (by decide +kernel)
theorem paid29 : Paid 29 := give 29 20162485361 26388279066624 24469789642021 39582418599936 36704684463031 1 16 25 24 19 5 (by decide +kernel) (by decide +kernel)
theorem paid32 : Paid 32 := give 32 8888196209 39582418599936 16180467411217 28179280429056 11519102287867 1 15 23 13 10 6 (by decide +kernel) (by decide +kernel)
theorem paid35 : Paid 35 := give 35 19357178993 3710851743744 3303625214937 63403380965376 56445533945851 1 10 11 4 10 8 (by decide +kernel) (by decide +kernel)
theorem paid36 : Paid 36 := give 36 8351325297 158329674399744 60812494968337 42268920643584 16234976378875 1 17 20 7 10 7 (by decide +kernel) (by decide +kernel)
theorem paid38 : Paid 38 := give 38 8082889841 52776558133248 19619269210021 42268920643584 15713137852411 1 17 17 4 10 7 (by decide +kernel) (by decide +kernel)
theorem paid41 : Paid 41 := give 41 18551872625 13194139533312 11257551151873 9895604649984 8443163363901 1 15 25 23 14 2 (by decide +kernel) (by decide +kernel)
theorem paid44 : Paid 44 := give 44 7277583473 19791209299968 6624218201905 18786186952704 6287832121339 1 14 15 7 10 5 (by decide +kernel) (by decide +kernel)
theorem paid47 : Paid 47 := give 47 17746566257 158329674399744 129226551807729 8349416423424 6814681442983 1 17 44 35 11 4 (by decide +kernel) (by decide +kernel)
theorem paid50 : Paid 50 := give 50 6472277105 39582418599936 11782420900113 28179280429056 8388071129083 1 15 23 13 10 6 (by decide +kernel) (by decide +kernel)
theorem paid53 : Paid 53 := give 53 16941259889 19791209299968 15420311224113 18786186952704 14637248544763 1 14 15 7 10 5 (by decide +kernel) (by decide +kernel)
theorem paid56 : Paid 56 := give 56 5666970737 52776558133248 13755207195211 18786186952704 4896262717435 1 17 18 7 10 5 (by decide +kernel) (by decide +kernel)
theorem paid59 : Paid 59 := give 59 16135953521 39582418599936 29374606944529 28179280429056 20912195764219 1 15 23 13 10 6 (by decide +kernel) (by decide +kernel)
theorem paid62 : Paid 62 := give 62 4861664369 3710851743744 829724052441 63403380965376 14176613302267 1 10 11 4 10 8 (by decide +kernel) (by decide +kernel)
theorem paid63 : Paid 63 := give 63 15599082609 158329674399744 113589053101585 42268920643584 30324616593403 1 17 20 7 10 7 (by decide +kernel) (by decide +kernel)
theorem paid65 : Paid 65 := give 65 15330647153 633318697598976 446537463053323 8226356490141696 5800201969729531 1 19 32 4 10 20 (by decide +kernel) (by decide +kernel)
theorem paid68 : Paid 68 := give 68 4056358001 3710851743744 692285098969 63403380965376 11828339933179 1 10 11 4 10 8 (by decide +kernel) (by decide +kernel)
theorem paid71 : Paid 71 := give 71 14525340785 19791209299968 13221287968561 18786186952704 12549894438907 1 14 15 7 10 5 (by decide +kernel) (by decide +kernel)
theorem paid74 : Paid 74 := give 74 3251051633 158329674399744 23673435541233 8349416423424 1248403827367 1 17 44 35 11 4 (by decide +kernel) (by decide +kernel)
theorem paid77 : Paid 77 := give 77 13720034417 39582418599936 24976560433425 28179280429056 17781164605435 1 15 23 13 10 6 (by decide +kernel) (by decide +kernel)
theorem paid80 : Paid 80 := give 80 2445745265 6597069766656 742057230265 9895604649984 1113085845397 1 14 9 8 15 3 (by decide +kernel) (by decide +kernel)
def Pays (l : List Nat) := ∀ n ∈ l, Paid n
theorem cons (n : Nat) {l : List Nat} (a : Paid n) (b : Pays l) : Pays (n::l) := by
 intro m hm
 rcases List.mem_cons.mp hm with e|e
 · exact e.symm ▸ a
 · exact b m e
theorem allPaid : Pays rows := by
 unfold rows
 refine cons 2 paid2 ?_
 refine cons 5 paid5 ?_
 refine cons 8 paid8 ?_
 refine cons 9 paid9 ?_
 refine cons 11 paid11 ?_
 refine cons 14 paid14 ?_
 refine cons 17 paid17 ?_
 refine cons 20 paid20 ?_
 refine cons 23 paid23 ?_
 refine cons 26 paid26 ?_
 refine cons 29 paid29 ?_
 refine cons 32 paid32 ?_
 refine cons 35 paid35 ?_
 refine cons 36 paid36 ?_
 refine cons 38 paid38 ?_
 refine cons 41 paid41 ?_
 refine cons 44 paid44 ?_
 refine cons 47 paid47 ?_
 refine cons 50 paid50 ?_
 refine cons 53 paid53 ?_
 refine cons 56 paid56 ?_
 refine cons 59 paid59 ?_
 refine cons 62 paid62 ?_
 refine cons 63 paid63 ?_
 refine cons 65 paid65 ?_
 refine cons 68 paid68 ?_
 refine cons 71 paid71 ?_
 refine cons 74 paid74 ?_
 refine cons 77 paid77 ?_
 refine cons 80 paid80 ?_
 intro n h
 simp at h
def test (j : Nat) := decide ((j%3=2 ∨ j%54=9) → j%81 ∈ rows)
theorem cover : (List.range 162).all test=true := by decide +kernel
theorem index (j : Nat) (h : j%3=2 ∨ j%54=9) : j%81∈rows := by
 have a := List.all_eq_true.mp cover (j%162) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
 unfold test at a
 rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 162), Nat.mod_mod_of_dvd _ (by decide : 54 ∣ 162), Nat.mod_mod_of_dvd _ (by decide : 81 ∣ 162)] at a
 exact of_decide_eq_true a h
theorem pair (j : Nat) (dv : 2^28 ∣ 9*j+7) (bad : j%3=2 ∨ j%54=9) : Pair j :=
  allPaid _ (index j bad) j dv rfl
end NexoPair104

namespace NexoCone104
open CentralBridge (LiveNow)
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522)
open NexoRest51
set_option maxHeartbeats 6000000
def Budget (i j : Nat) := 2^36*(756682*(j+1)+1)<newRank i
private theorem small (x j : Nat) (sz : x≤378341*(j+1)) :
    2^36*(2*x+1) ≤ 2^36*(756682*(j+1)+1) := by omega
private theorem enough (j a b : Nat) (pos : 10≤j) (lb : 1*(2*j+1) ≤ b)
    (sl : 4096*2^53*b <729*a) : 2^36*(756682*(j+1)+1)<a := by omega
private theorem large (j : Nat) (dv : 2^28 ∣ 9*j+7) : 10≤j := by
  have h := Nat.le_of_dvd (by omega : 0 < 9*j+7) dv
  omega
private theorem own (j : Nat) : j≤378341*(j+1) := by omega
theorem pay (i j : Nat)
    (cone : NexoStrictCone.Cone newRank LiveNow K17FirstTwo.Candidate Transfer i)
    (dv : 2^28 ∣ 9*j+7) (price : Budget i j) : Transfer j := by
  have lower (x : Nat) (sz : x≤378341*(j+1)) : newRank x < newRank i := by
    have ub : newRank x ≤ 2^36*(2*x+1) := Nat.mul_le_mul_right _ (TailSlack512.weightBound x)
    exact lt_of_le_of_lt (le_trans ub (small x j sz)) price
  by_cases bad : j%3=2 ∨ j%54=9
  · obtain ⟨x,y,lx,ox,ly,oy,hx,hy,f⟩ := NexoPair104.pair j dv bad
    exact f (cone x lx ox (lower x hx)) (cone y ly oy (lower y hy))
  · have d : 2^28 ∣ 9*j+7 := dvd_trans (by decide : 2^28 ∣ 2^28) dv
    obtain ⟨l,o⟩ := K2Admit1137.admission j d (fun a => bad (.inl a)) (fun b => bad (.inr b))
    exact cone j l o (lower j (own j))
theorem uniform (C : Nat → Prop) (ph : ∀ i, C i → i%2048=1137) (rem : K2Gate.Extra C)
    (i : Nat) (ih : ∀ k, LiveNow k → C k → newRank k < newRank i → Transfer k)
    (j : Nat) (dv : 2^28 ∣ 9*j+7) (sl : TailBudget.Slack (2^53) i j) : Transfer j := by
  apply pay i j (K2Band.cone C ph rem i ih) dv
  have lb : 1*(2*j+1) ≤ newRank j := Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (j%g.m=g.r)) weights522)
  exact enough j _ _ (large j dv) lb sl
end NexoCone104
