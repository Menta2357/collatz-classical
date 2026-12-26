import Q19Low

namespace Q19Last
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z j target highZ sub subAt paid)
open Q19Mask (entry goal firstP mid lower upper nine q lastP)
open P53Balance (NewDown weights522)

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

-- The physical chain outside the central bridge is shared by all three families.
theorem link_of_bridge (t : Nat) (get : Get (org t))
    (bridge : Converges (x.at t) → Converges (target.at t)) :
    Converges (Rest28Shadow34.m (Q19Mask.w (u t))) →
    Converges (3*Rest28Shadow34.m (Q19Mask.w (u t))-2) := by
  obtain ⟨p1,p2,p3⟩ := paid t get
  have b1 := shift_meet (xp (sub lastP)) 0 (xp j) 7 (by decide +kernel) t
  have b2 := shift_meet (yp j) 10 x 0 (by decide +kernel) t
  have b3 := shift_meet target 0 (sub lower) 13 (by decide +kernel) t
  rw [xp_at,xp_at,subAt] at b1
  rw [yp_at] at b2
  rw [subAt] at b3
  have e1 := shift_meet entry 1 (xp firstP) 0 (by decide +kernel) (u t)
  have e2 := shift_meet (yp firstP) 14 nine 0 (by decide +kernel) (u t)
  have e3 := shift_meet nine 5 upper 0 (by decide +kernel) (u t)
  have e4 := shift_meet upper 0 (xp mid) 2 (by decide +kernel) (u t)
  have e5 := shift_meet (yp mid) 12 (xp lastP) 0 (by decide +kernel) (u t)
  have e7 := shift_meet lower 0 q 5 (by decide +kernel) (u t)
  have e8 := shift_meet q 0 goal 15 (by decide +kernel) (u t)
  rw [xp_at] at e1 e4
  rw [yp_at] at e2
  rw [yp_at,xp_at] at e5
  rw [show Rest28Shadow34.m (Q19Mask.w (u t))=entry.at (u t) by dsimp [Rest28Shadow34.m,Q19Mask.w,entry,Prog.at];omega,
      show 3*entry.at (u t)-2=goal.at (u t) by dsimp [entry,goal,Prog.at];omega]
  intro start
  apply e8
  apply e7
  apply b3
  apply bridge
  apply b2
  apply p3
  apply b1
  exact e5 (p2 (e4 (e3 (e2 (p1 (e1 start))))))

theorem transfer_of_bridge (t : Nat) (get : Get (org t))
    (bridge : Converges (x.at t) → Converges (target.at t)) : Transfer (org t) :=
  Rest28Triple.route _ (link_of_bridge t get bridge) get

private theorem org_at (t : Nat) : org t = Q19Second.A+Q19Second.D*t := by
  unfold org Q19Mask.org Q19Mask.w u Q19Second.A Q19Second.D
    Q19Mask.A Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
  omega

private theorem priced (t0 period : Nat) (p : Prog) (v : Nat)
    (h : AutoRank.check weights522
      ⟨Q19Second.A+Q19Second.D*t0,Q19Second.D*period,p.a,p.d⟩ = true) :
    NewDown (org (t0+period*v)) (p.at v) := by
  rw [org_at]
  have eq : Q19Second.A+Q19Second.D*(t0+period*v) =
      (Q19Second.A+Q19Second.D*t0)+(Q19Second.D*period)*v := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eq]
  exact AutoRank.sound weights522
    ⟨Q19Second.A+Q19Second.D*t0,Q19Second.D*period,p.a,p.d⟩ h v

private theorem bridge_of_core (t : Nat)
    (core : Converges (z.at t) → Converges (highZ.at t)) :
    Converges (x.at t) → Converges (target.at t) := by
  have l := shift_meet x 2 z 0 (by decide +kernel) t
  have r := shift_meet highZ 0 target 2 (by decide +kernel) t
  exact fun a => r (core (l a))

def leaf6022 : Prog :=
  ⟨34735187554372347268300040334914485552171,
   1511855301198984943876460473468006195789824⟩
private def z6022 : Prog := ⟨z.at 6022,z.d*262144⟩
private def h6022 : Prog := ⟨highZ.at 6022,highZ.d*262144⟩

private theorem route6022 (v : Nat) (leaf : Transfer (leaf6022.at v)) :
    Converges (x.at (6022+262144*v)) →
    Converges (target.at (6022+262144*v)) := by
  have l := shift_meet z6022 18 (xp leaf6022) 26 (by decide +kernel) v
  have r := shift_meet (yp leaf6022) 26 h6022 18 (by decide +kernel) v
  rw [xp_at,show z6022.at v=z.at (6022+262144*v) by dsimp [z6022,z,Prog.at];omega] at l
  rw [yp_at,show h6022.at v=highZ.at (6022+262144*v) by dsimp [h6022,highZ,z,Prog.at];omega] at r
  exact bridge_of_core _ (fun start => r (leaf (l start)))

theorem transfer6022 (v : Nat) (get : Get (org (6022+262144*v))) :
    Transfer (org (6022+262144*v)) := by
  have ph : leaf6022.at v%2048≠167 ∧ leaf6022.at v%2048≠1021 := by
    dsimp [leaf6022,Prog.at];omega
  have down := priced 6022 262144 leaf6022 v (by decide +kernel)
  have leaf := Q19Exact.payExact (p:=leaf6022) (w:=v)
    (by decide +kernel) (by decide +kernel) down ph (by decide +kernel) get
  exact transfer_of_bridge _ get (route6022 v leaf)

def leaf16060 : Prog :=
  ⟨8683785624392793942308362486205459509107,
   17717054310925604811052271173453197606912⟩
private def z16060 : Prog := ⟨z.at 16060,z.d*32768⟩
private def h16060 : Prog := ⟨highZ.at 16060,highZ.d*32768⟩

private theorem route16060 (v : Nat) (leaf : Transfer (leaf16060.at v)) :
    Converges (x.at (16060+32768*v)) →
    Converges (target.at (16060+32768*v)) := by
  have l := shift_meet z16060 15 (xp leaf16060) 18 (by decide +kernel) v
  have r := shift_meet (yp leaf16060) 18 h16060 15 (by decide +kernel) v
  rw [xp_at,show z16060.at v=z.at (16060+32768*v) by dsimp [z16060,z,Prog.at];omega] at l
  rw [yp_at,show h16060.at v=highZ.at (16060+32768*v) by dsimp [h16060,highZ,z,Prog.at];omega] at r
  exact bridge_of_core _ (fun start => r (leaf (l start)))

theorem transfer16060 (v : Nat) (get : Get (org (16060+32768*v))) :
    Transfer (org (16060+32768*v)) := by
  have ph : leaf16060.at v%2048≠167 ∧ leaf16060.at v%2048≠1021 := by
    dsimp [leaf16060,Prog.at];omega
  have down := priced 16060 32768 leaf16060 v (by decide +kernel)
  have leaf := Q19Exact.payExact (p:=leaf16060) (w:=v)
    (by decide +kernel) (by decide +kernel) down ph (by decide +kernel) get
  exact transfer_of_bridge _ get (route16060 v leaf)

def leaf13734 : Prog :=
  ⟨19803093995189625253178128189984404261129,
   94490956324936558992278779591750387236864⟩
private def z13734 : Prog := ⟨z.at 13734,z.d*65536⟩
private def h13734 : Prog := ⟨highZ.at 13734,highZ.d*65536⟩

private theorem route13734 (v : Nat) (leaf : Transfer (leaf13734.at v)) :
    Converges (x.at (13734+65536*v)) →
    Converges (target.at (13734+65536*v)) := by
  have l := shift_meet z13734 16 (xp leaf13734) 22 (by decide +kernel) v
  have r := shift_meet (yp leaf13734) 22 h13734 16 (by decide +kernel) v
  rw [xp_at,show z13734.at v=z.at (13734+65536*v) by dsimp [z13734,z,Prog.at];omega] at l
  rw [yp_at,show h13734.at v=highZ.at (13734+65536*v) by dsimp [h13734,highZ,z,Prog.at];omega] at r
  exact bridge_of_core _ (fun start => r (leaf (l start)))

theorem transfer13734 (v : Nat) (get : Get (org (13734+65536*v))) :
    Transfer (org (13734+65536*v)) := by
  have ph : leaf13734.at v%2048≠167 ∧ leaf13734.at v%2048≠1021 := by
    dsimp [leaf13734,Prog.at];omega
  have down := priced 13734 65536 leaf13734 v (by decide +kernel)
  have leaf := Q19Exact.payExact (p:=leaf13734) (w:=v)
    (by decide +kernel) (by decide +kernel) down ph (by decide +kernel) get
  exact transfer_of_bridge _ get (route13734 v leaf)

def Last (t : Nat) : Prop :=
  (∃ v, t=16060+32768*v) ∨
  (∃ v, t=6022+262144*v) ∨
  (∃ v, t=13734+65536*v)

theorem transfer_last (t : Nat) (h : Last t) (get : Get (org t)) : Transfer (org t) := by
  rcases h with ⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  · exact transfer16060 v get
  · exact transfer6022 v get
  · exact transfer13734 v get

theorem result (t : Nat) (h : Last t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧
    (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,
   (Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer_last t h⟩

end Q19Last
