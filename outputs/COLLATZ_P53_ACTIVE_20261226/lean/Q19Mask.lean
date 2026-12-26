import Q19Route
namespace Q19Mask
open TerrasClock VecinosResiduals GapSkewFast103 Frontier2047HostPartition
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
open Rest28Triple (Get)
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 800000000
set_option maxRecDepth 32768
def w (v : Nat) := 19+2^31*v
def org (v : Nat) := Rest28Shadow34.a+ad*w v
def entry : Prog := ⟨384616248552102464875039402,41625203116509684824685610222485504⟩
def goal : Prog := ⟨3*entry.a-2,3*entry.d⟩
def firstP : Prog := ⟨64102708092017077479173233,6937533852751614137447601703747584⟩
def mid : Prog := ⟨21052638172771465007639720955,2278427766322737244219685078890586112⟩
def lastP : Prog := ⟨1248972430660025878138782273,135170397269635046471040887248635846⟩
def lower : Prog := ⟨5263159543192866251909930239,569606941580684311054921269722646528⟩
def upper : Prog := ⟨27*lower.a-1,27*lower.d⟩
def q : Prog := ⟨18713456153574635562346418627,2025269125620210883750831181236076544⟩
def nine : Prog := ⟨9*q.a+2,9*q.d⟩

theorem apart (v : Nat) (u : Net11.Port) (t : Nat) : mid.at v ≠ Net11.target u t := by
  cases u <;> dsimp [mid,Prog.at,Net11.target] <;> omega
def A := Rest28Shadow34.a+ad*19
def D := ad*2^31
theorem price {p : Prog} (ok : AutoRank.check weights522 ⟨A,D,p.a,p.d⟩=true) (v : Nat) :
    NewDown (org v) (p.at v) := by
  rw [show org v=A+D*v by unfold org w A D Rest28Shadow34.a ad; omega]
  exact AutoRank.sound weights522 ⟨A,D,p.a,p.d⟩ ok v


def more : List Nat := [3,6,8,12,15,26,30,37,41,48,50,55,60,62]
def classes := 0 :: more
def row (c : Nat) : Prog := ⟨lastP.at c, lastP.d*64⟩
def Good (c : Nat) : Prop :=
  Var167.checkLeaf (10^30,10^30) (row c) ∧ Var167.neq (row c) 167 ∧ Var167.neq (row c) 1021 ∧ AvoidGate (row c).a (row c).d ∧
  AutoRank.check weights522 ⟨A+D*c,D*64,(row c).a,(row c).d⟩ = true
instance (c : Nat) : Decidable (Good c) := by unfold Good; infer_instance

theorem table : more.all (fun c => decide (Good c)) = true := by decide +kernel

theorem paid (c v : Nat) (hc : c ∈ more) (get : Get (org (c+64*v))) :
    Transfer (firstP.at (c+64*v)) ∧ Transfer (mid.at (c+64*v)) ∧ Transfer (lastP.at (c+64*v)) := by
  refine ⟨?_,?_,?_⟩
  · exact ShadowHeights.pay (p:=firstP) (w:=c+64*v) (by decide +kernel)
      (price (p:=firstP) (by decide +kernel) _) (by dsimp [firstP,Prog.at];omega) (by decide +kernel) get
  · exact Q19Route.payExact (p:=mid) (w:=c+64*v) (by decide +kernel) (apart _)
      (price (p:=mid) (by decide +kernel) _) (by dsimp [mid,Prog.at];omega) (by decide +kernel) get
  · have g : Good c := of_decide_eq_true (List.all_eq_true.mp table c hc)
    have pr : NewDown (org (c+64*v)) ((row c).at v) := by
      rw [show org (c+64*v)=A+D*c+D*64*v by unfold org w A D Rest28Shadow34.a ad; omega]
      exact AutoRank.sound weights522 ⟨A+D*c,D*64,(row c).a,(row c).d⟩ g.2.2.2.2 v
    rw [show lastP.at (c+64*v)=(row c).at v by dsimp [row,Prog.at,lastP];omega]
    exact ShadowHeights.pay g.1 pr ⟨Var167.notPhase v g.2.1, Var167.notPhase v g.2.2.1⟩ g.2.2.2.1 get

theorem link (v : Nat) (hp : Transfer (firstP.at v) ∧ Transfer (mid.at v) ∧ Transfer (lastP.at v)) :
    Converges (m (w v)) → Converges (3*m (w v)-2) := by
  have e1 := shift_meet entry 1 (xp firstP) 0 (by decide +kernel) v
  have e2 := shift_meet (yp firstP) 14 nine 0 (by decide +kernel) v
  have e3 := shift_meet nine 5 upper 0 (by decide +kernel) v
  have e4 := shift_meet upper 0 (xp mid) 2 (by decide +kernel) v
  have e5 := shift_meet (yp mid) 12 (xp lastP) 0 (by decide +kernel) v
  have e6 := shift_meet (yp lastP) 0 lower 10 (by decide +kernel) v
  have e7 := shift_meet lower 0 q 5 (by decide +kernel) v
  have e8 := shift_meet q 0 goal 15 (by decide +kernel) v
  rw [xp_at] at e1 e4
  rw [yp_at] at e2 e6
  rw [yp_at,xp_at] at e5
  rw [show m (w v)=entry.at v by dsimp [m,w,entry,Prog.at];omega,
      show 3*entry.at v-2=goal.at v by dsimp [entry,goal,Prog.at];omega]
  obtain ⟨p1,p2,p3⟩ := hp
  exact fun h => e8 (e7 (e6 (p3 (e5 (p2 (e4 (e3 (e2 (p1 (e1 h))))))))))


theorem transfer (c v : Nat) (hc : c ∈ classes) (get : Get (org (c+64*v))) :
    Transfer (org (c+64*v)) := by
  rcases List.mem_cons.mp hc with rfl|h
  · have eq : org (0+64*v) = Q19Route.org v := by
      unfold org w Q19Route.org Q19Route.w a ad
      omega
    rw [eq] at get ⊢
    exact Q19Route.transfer v get
  · exact Rest28Triple.route _ (link _ (paid c v h get)) get

theorem result (u : Nat) (hu : u%64 ∈ classes) :
    LiveNow (org u) ∧ ¬K17FirstTwo.Candidate (org u) ∧ (Get (org u) → Transfer (org u)) := by
  refine ⟨(Rest28Mixed.fresh (w u)).1,(Rest28Mixed.fresh (w u)).2,?_⟩
  simpa only [Nat.mod_add_div] using transfer (u%64) (u/64) hu

theorem count : classes.Nodup ∧ classes.length=15 ∧ classes.all (· < 64) = true := by
  decide +kernel
end Q19Mask
