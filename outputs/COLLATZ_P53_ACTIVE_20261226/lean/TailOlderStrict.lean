import TailFlattenBudget
namespace Tail49Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
open P53Local49
open P53Local345 (Meet move)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem checked : P53Local49.extra.all (AutoRank.check weights522) = true := by decide +kernel

theorem runRoute {a lim x n : Nat} (ih : ∀ j, NewDown a j → Transfer j)
    (route : P53Local49.Route a lim x n) : Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur =>
    exact fun hx => recur (ih _ (AutoRank.contraction checked ok.1) ((move cross).mp hx))

theorem dispatch (i : Nat) (ih : ∀ j, NewDown i j → Transfer j) (s : AutoRank.Sector)
    (m : s ∈ supports) (active : i%s.m = s.r) : Transfer i := by
  simp only [supports,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change i%6144=2097 at active
    have form : i=2097+6144*(i/6144) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route2097 _)
  · change i%165888=98353 at active
    have form : i=98353+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route98353 _)
  · change i%18432=49 at active
    have form : i=49+18432*(i/18432) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route49 _)
  · change i%18432=12337 at active
    have form : i=12337+18432*(i/18432) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route12337 _)
  · change i%165888=6193 at active
    have form : i=6193+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route6193 _)
  · change i%165888=24625 at active
    have form : i=24625+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route24625 _)
  · change i%165888=43057 at active
    have form : i=43057+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route43057 _)
  · change i%165888=61489 at active
    have form : i=61489+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route61489 _)
  · change i%165888=79921 at active
    have form : i=79921+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route79921 _)
  · change i%165888=116785 at active
    have form : i=116785+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route116785 _)
  · change i%165888=135217 at active
    have form : i=135217+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route135217 _)
  · change i%165888=153649 at active
    have form : i=153649+165888*(i/165888) := by omega
    rw [form] at ih ⊢
    exact runRoute ih (route153649 _)

theorem phase49 (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have h := multiplicity i p
  rw [if_neg (P53Local322.needTernary need)] at h
  cases eq : matching i with
  | nil => simp [eq] at h
  | cons s l =>
    have hit : s ∈ matching i := by rw [eq]; simp
    have ok := List.mem_filter.mp hit
    exact dispatch i ih s ok.1 (of_decide_eq_true ok.2)


#print axioms checked
#print axioms phase49
end Tail49Strict
namespace Tail43Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
open P53Local43
open P53Local345 (Meet move)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

theorem checked : P53Local43.extra.all (AutoRank.check weights522) = true := by decide +kernel

theorem runRoute {a lim x n : Nat} (ih : ∀ j, NewDown a j → Transfer j)
    (route : P53Local43.Route a lim x n) : Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur =>
    exact fun hx => recur (ih _ (AutoRank.contraction checked ok.1) ((move cross).mp hx))

theorem phase43 (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  rcases liveSplit p need with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact runRoute ih (route43 t)
  · exact runRoute ih (route2091 t)


#print axioms checked
#print axioms phase43
end Tail43Strict
namespace Tail29Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
open P53Local29
open P53Local345 (Meet move)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def safeRow (r : Four.Row) : Bool :=
  decide (r.a % Nat.gcd r.d 2048 ≠ 29 % Nat.gcd r.d 2048) || AutoRank.check weights522 r

theorem checked : P53Local29.rows.all safeRow = true := by decide +kernel

theorem down {j i : Nat} (p : P53Local29.Target i)
    (e : AutoRank.Edge P53Local29.rows j i) : NewDown i j := by
  obtain ⟨r,hr,t,rfl,rfl⟩ := e
  have v := List.all_eq_true.mp checked r hr
  simp only [safeRow,Bool.or_eq_true,decide_eq_true_eq] at v
  rcases v with bad|ok
  · exact (P53Three.affineAvoid (t:=t) bad p).elim
  · exact AutoRank.sound weights522 r ok t

theorem runRoute {a lim x n : Nat} (p : P53Local29.Target a)
    (ih : ∀ j, NewDown a j → Transfer j)
    (route : P53Local29.Route a lim x n) : Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur =>
    exact fun hx => recur (ih _ (down p ok.1) ((move cross).mp hx))

theorem phase29 (i : Nat) (p : P53Local29.Target i) (need : P53Weighted.Need i)
    (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  rcases P53Local29.liveSplit p need with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact runRoute p ih (route2077 t)
  · exact runRoute p ih (route4125 t)

#print axioms checked
#print axioms phase29
end Tail29Strict
namespace Tail376Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
open P53Local376
open P53Local345 (Meet move)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def safeRow (q : Nat) (r : Four.Row) : Bool :=
  decide (r.a % Nat.gcd r.d 2048 ≠ q % Nat.gcd r.d 2048) || AutoRank.check weights522 r

theorem checked (q : Nat) (hq : q=21 ∨ q=31 ∨ q=217 ∨ q=1557) :
    P53Local376.rows.all (safeRow q) = true := by
  rcases hq with rfl|rfl|rfl|rfl <;> decide +kernel

theorem down {j i q : Nat} (hq : q=21 ∨ q=31 ∨ q=217 ∨ q=1557) (p : i%2048=q)
    (e : AutoRank.Edge P53Local376.rows j i) : NewDown i j := by
  obtain ⟨r,hr,t,rfl,rfl⟩ := e
  have v := List.all_eq_true.mp (checked q hq) r hr
  simp only [safeRow,Bool.or_eq_true,decide_eq_true_eq] at v
  rcases v with bad|ok
  · exact (P53Three.affineAvoid (t:=t) bad p).elim
  · exact AutoRank.sound weights522 r ok t

theorem runRoute {a lim x n q : Nat} (hq : q=21 ∨ q=31 ∨ q=217 ∨ q=1557)
    (p : a%2048=q) (ih : ∀ j, NewDown a j → Transfer j)
    (route : P53Local376.Route a lim x n) : Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur =>
    exact fun hx => recur (ih _ (down hq p ok.1) ((move cross).mp hx))

theorem phase21 (i : Nat) (p : i%2048=21) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have form : i=21+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact runRoute (by decide : 21=21 ∨ 21=31 ∨ 21=217 ∨ 21=1557) (by omega) ih (route21 _)

theorem phase31 (i : Nat) (p : i%2048=31) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  by_cases par : i%4096=31
  · have form : i=31+4096*(i/4096) := by omega
    rw [form] at ih ⊢
    exact runRoute (by decide : 31=21 ∨ 31=31 ∨ 31=217 ∨ 31=1557) (by omega) ih (route31 _)
  · have form : i=2079+4096*(i/4096) := by omega
    rw [form]
    exact Base0Direct27.transfer _ (P53Local322.odd31 _)

theorem phase217 (i : Nat) (p : i%2048=217) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have form : i=217+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact runRoute (by decide : 217=21 ∨ 217=31 ∨ 217=217 ∨ 217=1557) (by omega) ih (route217 _)

theorem phase1557 (i : Nat) (p : i%2048=1557) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have form : i=1557+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact runRoute (by decide : 1557=21 ∨ 1557=31 ∨ 1557=217 ∨ 1557=1557) (by omega) ih (route1557 _)

theorem phaseBoth (i : Nat) (p : P53Local376.Target i) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i :=
  p.elim (fun h => phase217 i h ih) (fun h => phase1557 i h ih)

#print axioms checked
#print axioms phase21
#print axioms phase31
#print axioms phaseBoth
end Tail376Strict
namespace Tail39Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
open P53Local353
open P53Local345 (Meet move)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def safeRow (q : Nat) (r : Four.Row) : Bool :=
  decide (r.a % Nat.gcd r.d 2048 ≠ q % Nat.gcd r.d 2048) || AutoRank.check weights522 r

theorem checked (q : Nat) (hq : q=39) :
    P53Local353.rows.all (safeRow q) = true := by
  subst q; decide +kernel

theorem down {j i q : Nat} (hq : q=39) (p : i%2048=q)
    (e : AutoRank.Edge P53Local353.rows j i) : NewDown i j := by
  obtain ⟨r,hr,t,rfl,rfl⟩ := e
  have v := List.all_eq_true.mp (checked q hq) r hr
  simp only [safeRow,Bool.or_eq_true,decide_eq_true_eq] at v
  rcases v with bad|ok
  · exact (P53Three.affineAvoid (t:=t) bad p).elim
  · exact AutoRank.sound weights522 r ok t

theorem runRoute {a lim x n q : Nat} (hq : q=39)
    (p : a%2048=q) (ih : ∀ j, NewDown a j → Transfer j)
    (route : P53Local353.Route a lim x n) : Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur =>
    exact fun hx => recur (ih _ (down hq p ok.1) ((move cross).mp hx))

theorem phase39 (i : Nat) (p : P53Local353.Target i) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  unfold P53Local353.Target at p
  have form : i=39+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact runRoute (by decide : 39=39) (by omega) ih (route39 _)
#print axioms phase39
end Tail39Strict

namespace Tail3337Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
open P53Local345
open P53Local345 (Meet move)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def safeRow (q : Nat) (r : Four.Row) : Bool :=
  decide (r.a % Nat.gcd r.d 2048 ≠ q % Nat.gcd r.d 2048) || AutoRank.check weights522 r

theorem checked (q : Nat) (hq : q=33 ∨ q=37) :
    P53Local345.rows.all (safeRow q) = true := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem down {j i q : Nat} (hq : q=33 ∨ q=37) (p : i%2048=q)
    (e : AutoRank.Edge P53Local345.rows j i) : NewDown i j := by
  obtain ⟨r,hr,t,rfl,rfl⟩ := e
  have v := List.all_eq_true.mp (checked q hq) r hr
  simp only [safeRow,Bool.or_eq_true,decide_eq_true_eq] at v
  rcases v with bad|ok
  · exact (P53Three.affineAvoid (t:=t) bad p).elim
  · exact AutoRank.sound weights522 r ok t

theorem runRoute {a lim x n q : Nat} (hq : q=33 ∨ q=37)
    (p : a%2048=q) (ih : ∀ j, NewDown a j → Transfer j)
    (route : P53Local345.Route a lim x n) : Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur =>
    exact fun hx => recur (ih _ (down hq p ok.1) ((move cross).mp hx))

theorem phase33 (i : Nat) (p : i%2048=33) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have form : i=33+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact runRoute (by decide : 33=33 ∨ 33=37) (by omega) ih (route33 _)

theorem branch37 (t : Nat) (ih : ∀ j, NewDown (37+6144*t) j → Transfer j) :
    Transfer (37+6144*t) :=
  runRoute (by decide : 37=33 ∨ 37=37) (by omega) ih (route37 t)

theorem holdout37 (t : Nat) (ih : ∀ j, NewDown (2085+6144*t) j → Transfer j) :
    Transfer (2085+6144*t) := by
  intro hx
  have x0 := (P53Three.meeting (Holdout37.path0 t) (Holdout37.path1 t)).mp hx
  have y0 := ih (4171+12288*t) (AutoRank.sound weights522 ⟨2085,6144,4171,12288⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (Holdout37.path2 t) (Holdout37.path3 t)).mp y0
  have y1 := ih (14079+41472*t) (AutoRank.sound weights522 ⟨2085,6144,14079,41472⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (Holdout37.path4 t) (Holdout37.path5 t)).mp y1
  have y2 := ih (4271893+12582912*t) (AutoRank.sound weights522 ⟨2085,6144,4271893,12582912⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (Holdout37.path6 t) (Holdout37.path7 t)).mp y2
  have y3 := ih (100117+294912*t) (AutoRank.sound weights522 ⟨2085,6144,100117,294912⟩ (by decide +kernel) t) x3
  exact (P53Three.meeting (Holdout37.path8 t) (Holdout37.path9 t)).mp y3

theorem phase37 (i : Nat) (p : i%2048=37) (need : P53Weighted.Need i)
    (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  rcases Holdout37.liveSplit p need with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact branch37 t ih
  · exact holdout37 t ih
#print axioms phase33
#print axioms phase37
end Tail3337Strict

namespace Tail677Strict
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem branch0 (t : Nat) (ih : ∀ j, NewDown (7+2048*t) j → Transfer j) : Transfer (7+2048*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53Repair677.path0_0 t) (P53Repair677.path0_1 t)).mp hx
  have y0 := ih (1137+294912*t) (AutoRank.sound weights522 ⟨7,2048,1137,294912⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53Repair677.path0_2 t) (P53Repair677.path0_3 t)).mp y0
  have y1 := ih (48541+12582912*t) (AutoRank.sound weights522 ⟨7,2048,48541,12582912⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53Repair677.path0_4 t) (P53Repair677.path0_5 t)).mp y1
  have y2 := ih (46075+11943936*t) (AutoRank.sound weights522 ⟨7,2048,46075,11943936⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53Repair677.path0_6 t) (P53Repair677.path0_7 t)).mp y2
  have y3 := ih (319+82944*t) (AutoRank.sound weights522 ⟨7,2048,319,82944⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53Repair677.path0_8 t) (P53Repair677.path0_9 t)).mp y3
  have y4 := ih (145381+37748736*t) (AutoRank.sound weights522 ⟨7,2048,145381,37748736⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53Repair677.path0_10 t) (P53Repair677.path0_11 t)).mp y4
  have y5 := ih (2269+589824*t) (AutoRank.sound weights522 ⟨7,2048,2269,589824⟩ (by decide +kernel) t) x5
  exact (P53Three.meeting (P53Repair677.path0_12 t) (P53Repair677.path0_13 t)).mp y5

theorem branch1 (t : Nat) (ih : ∀ j, NewDown (2725+6144*t) j → Transfer j) : Transfer (2725+6144*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53Repair677.path1_0 t) (P53Repair677.path1_1 t)).mp hx
  have y0 := ih (348913+786432*t) (AutoRank.sound weights522 ⟨2725,6144,348913,786432⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53Repair677.path1_2 t) (P53Repair677.path1_3 t)).mp y0
  have y1 := ih (1570111+3538944*t) (AutoRank.sound weights522 ⟨2725,6144,1570111,3538944⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53Repair677.path1_4 t) (P53Repair677.path1_5 t)).mp y1
  have y2 := ih (7065501+15925248*t) (AutoRank.sound weights522 ⟨2725,6144,7065501,15925248⟩ (by decide +kernel) t) x2
  have x3 := (P53Three.meeting (P53Repair677.path1_6 t) (P53Repair677.path1_7 t)).mp y2
  have y3 := ih (33495649+75497472*t) (AutoRank.sound weights522 ⟨2725,6144,33495649,75497472⟩ (by decide +kernel) t) x3
  have x4 := (P53Three.meeting (P53Repair677.path1_8 t) (P53Repair677.path1_9 t)).mp y3
  have y4 := ih (2093473+4718592*t) (AutoRank.sound weights522 ⟨2725,6144,2093473,4718592⟩ (by decide +kernel) t) x4
  have x5 := (P53Three.meeting (P53Repair677.path1_10 t) (P53Repair677.path1_11 t)).mp y4
  have y5 := ih (2791291+6291456*t) (AutoRank.sound weights522 ⟨2725,6144,2791291,6291456⟩ (by decide +kernel) t) x5
  have x6 := (P53Three.meeting (P53Repair677.path1_12 t) (P53Repair677.path1_13 t)).mp y5
  have y6 := ih (147193+331776*t) (AutoRank.sound weights522 ⟨2725,6144,147193,331776⟩ (by decide +kernel) t) x6
  exact (P53Three.meeting (P53Repair677.path1_14 t) (P53Repair677.path1_15 t)).mp y6

theorem branch2 (t : Nat) (ih : ∀ j, NewDown (4773+6144*t) j → Transfer j) : Transfer (4773+6144*t) := by
  intro hx
  have x0 := (P53Three.meeting (P53Repair677.path2_0 t) (P53Repair677.path2_1 t)).mp hx
  have y0 := ih (9547+12288*t) (AutoRank.sound weights522 ⟨4773,6144,9547,12288⟩ (by decide +kernel) t) x0
  have x1 := (P53Three.meeting (P53Repair677.path2_2 t) (P53Repair677.path2_3 t)).mp y0
  have y1 := ih (76381+98304*t) (AutoRank.sound weights522 ⟨4773,6144,76381,98304⟩ (by decide +kernel) t) x1
  have x2 := (P53Three.meeting (P53Repair677.path2_4 t) (P53Repair677.path2_5 t)).mp y1
  have y2 := ih (229141+294912*t) (AutoRank.sound weights522 ⟨4773,6144,229141,294912⟩ (by decide +kernel) t) x2
  exact (P53Three.meeting (P53Repair677.path2_6 t) (P53Repair677.path2_7 t)).mp y2

theorem phase677 (i : Nat) (ph : i%2048=677) (need : P53Weighted.Need i)
    (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have h := P53Local322.needTernary need
  have eq : i = 2048*(i/2048)+677 := by omega
  by_cases z : (i/2048)%3=1
  · have f : i=2725+6144*(i/2048/3) := by omega
    rw [f] at ih ⊢
    exact branch1 _ ih
  · have o : (i/2048)%3=2 := by omega
    have f : i=4773+6144*(i/2048/3) := by omega
    rw [f] at ih ⊢
    exact branch2 _ ih

theorem phase7 (i : Nat) (p : i%2048=7) (ih : ∀ j, NewDown i j → Transfer j) : Transfer i := by
  have form : i=7+2048*(i/2048) := by omega
  rw [form] at ih ⊢
  exact branch0 _ ih
#print axioms phase677
#print axioms phase7
end Tail677Strict
