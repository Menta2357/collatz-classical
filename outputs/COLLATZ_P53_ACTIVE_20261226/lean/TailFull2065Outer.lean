import TailSlack48
namespace TailFull2065Outer
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailSlack48 (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open No1873 (j k)
open No1793 (p q)
open Post1793 (u v w)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem paid (p root : Prog) (t outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤48*root.a) (bd : p.d≤48*root.d)
    (slack : Slack outer (root.at t)) (get : Get outer) : Transfer (p.at t) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at t≤48*root.at t := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have lo := Nat.mul_le_mul_right (2*root.at t+1)
    (show 1 ≤ AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [wt] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  have price : newRank (p.at t)≤48*newRank (root.at t) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi (Nat.le_trans (by omega) (Nat.mul_le_mul_left 48 lo))
  exact Q19Exact.payExact (p:=p) (w:=t) ok sep
    (TailSlack48.payDetour outer (root.at t) (p.at t) slack price)
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get

private theorem meet_kp (t : Nat) : Converges (X (No1873.k t)) → Converges (X (p t)) := by
  have h := shift_meet (xp ⟨268033,60183678025728⟩) 22
    (xp ⟨21201,4760622968832⟩) 12 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_pq (t : Nat) : Converges (Y (p t)) → Converges (X (q t)) := by
  have h := shift_meet (yp ⟨21201,4760622968832⟩) 12
    (xp ⟨22335,5015306502144⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_qk (t : Nat) : Converges (Y (q t)) → Converges (Y (No1873.k t)) := by
  have h := shift_meet (yp ⟨22335,5015306502144⟩) 20
    (yp ⟨268033,60183678025728⟩) 22 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem routeK (t : Nat) (pp : Transfer (p t)) (pq : Transfer (q t)) : Transfer (No1873.k t) :=
  fun hx => meet_qk t (pq (meet_pq t (pp (meet_kp t hx))))

private theorem meet_pu (t : Nat) : Converges (X (No1793.p t)) → Converges (X (u t)) := by
  have h := shift_meet (xp ⟨21201,4760622968832⟩) 12 (xp ⟨979,220150628352⟩) 25 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_uv (t : Nat) : Converges (Y (u t)) → Converges (X (v t)) := by
  have h := shift_meet (yp ⟨979,220150628352⟩) 25 (xp ⟨1957,440301256704⟩) 26 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_vw (t : Nat) : Converges (Y (v t)) → Converges (X (w t)) := by
  have h := shift_meet (yp ⟨1957,440301256704⟩) 26 (xp ⟨2481,557256278016⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_wp (t : Nat) : Converges (Y (w t)) → Converges (Y (No1793.p t)) := by
  have h := shift_meet (yp ⟨2481,557256278016⟩) 20 (yp ⟨21201,4760622968832⟩) 12 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem routeP (t : Nat) (pu : Transfer (u t)) (pv : Transfer (v t))
    (pw : Transfer (w t)) : Transfer (No1793.p t) :=
  fun hx => meet_wp t (pw (meet_vw t (pv (meet_uv t (pu (meet_pu t hx))))))


private theorem meet_cj (t : Nat) : Converges (X (Full2065.c t)) → Converges (X (j t)) := by
  have h := shift_meet (xp ⟨3921,880602513408⟩) 27 (xp ⟨183,41278242816⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_jk (t : Nat) : Converges (Y (j t)) → Converges (X (k t)) := by
  have h := shift_meet (yp ⟨183,41278242816⟩) 21 (xp ⟨268033,60183678025728⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_kc (t : Nat) : Converges (Y (k t)) → Converges (Y (Full2065.c t)) := by
  have h := shift_meet (yp ⟨268033,60183678025728⟩) 22 (yp ⟨3921,880602513408⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem route_c (t : Nat) (pj : Transfer (j t)) (pk : Transfer (k t)) : Transfer (Full2065.c t) :=
  fun hx => meet_kc t (pk (meet_jk t (pj (meet_cj t hx))))



private theorem meet_ab (t : Nat) : Converges (X (Full2065.a t)) → Converges (X (Full2065.b t)) := by
  have h := shift_meet (xp ⟨2065,463856467968⟩) 34 (xp ⟨261,57982058496⟩) 31 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_bc (t : Nat) : Converges (Y (Full2065.b t)) → Converges (X (Full2065.c t)) := by
  have h := shift_meet (yp ⟨261,57982058496⟩) 31 (xp ⟨3921,880602513408⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_ca (t : Nat) : Converges (Y (Full2065.c t)) → Converges (Y (Full2065.a t)) := by
  have h := shift_meet (yp ⟨3921,880602513408⟩) 27 (yp ⟨2065,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem route (t : Nat) (pb : Transfer (Full2065.b t)) (pc : Transfer (Full2065.c t)) : Transfer (Full2065.a t) :=
  fun hx => meet_ca t (pc (meet_bc t (pb (meet_ab t hx))))

theorem restore_full (t outer : Nat) (slack : Slack outer (Full2065.a t)) (get : Get outer) : Transfer (Full2065.a t) := by
  let r : Prog := ⟨2065,463856467968⟩
  have hs : Slack outer (r.at t) := by simpa [r,Prog.at,Full2065.a] using slack
  have pJ := paid ⟨183,41278242816⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have pPU := paid ⟨979,220150628352⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have pPV := paid ⟨1957,440301256704⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have pPW := paid ⟨2481,557256278016⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have hP := routeP t pPU pPV pPW
  have pAU := paid ⟨41829,9393093476352⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have hU := Joint1001.route_u t pAU
  have pBV := paid ⟨33501,7522959753216⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have pCV := paid ⟨66075,14843406974976⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have pDV := paid ⟨47061,10567230160896⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have pEV := paid ⟨89343,20061226008576⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  have hV := Joint1001.route_v t pBV pCV pDV pEV
  have hQ := No1855.route t hU hV
  have hK := routeK t hP hQ
  have hC := route_c t pJ hK
  have pB := paid ⟨261,57982058496⟩ r t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hs get
  exact route t pB hC


#print axioms restore_full
end TailFull2065Outer
