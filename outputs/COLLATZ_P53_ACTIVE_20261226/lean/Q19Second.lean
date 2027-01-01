import Q19Point
namespace Q19Second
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
set_option maxHeartbeats 600000
set_option maxRecDepth 16384


open JointGate92V7Last22Guard (AvoidGate gateRows)
open Rest28Triple (Get)
open Rest28Shadow34 (ad)
open Q19Exact (off separate checkLeaf)

open PortNightSeparation (oldRows)

open Q19Point (pt clearRows congested)

def j : Prog := ⟨925611280726506948363355344788041887,1139213883161368622109842539445293056⟩
def x : Prog := ⟨5930601184420519617394506266752287917,7299201452560292509436207911426335684⟩
def z : Prog := ⟨4447950888315389713045879700064215938,5474401089420219382077155933569751763⟩
def u (t : Nat) := 13+16*t
def org (t : Nat) := Q19Mask.org (u t)
def Guard (t : Nat) := ∃ k : Nat, z.at t=7+8*k ∧ Offset4Macro.Guard (17+18*k)
def target : Prog := ⟨9*x.a+2,9*x.d⟩
def highZ : Prog := ⟨27*z.a-1,27*z.d⟩

theorem bridge (t : Nat) (h : Guard t) : Converges (x.at t) → Converges (target.at t) := by
  obtain ⟨k,e,hk⟩ := h
  have l := shift_meet x 2 z 0 (by decide +kernel) t
  have r := shift_meet highZ 0 target 2 (by decide +kernel) t
  have f := shift_meet ⟨7,8⟩ 2 ⟨17,18⟩ 0 (by decide +kernel) k
  have g := shift_meet ⟨47,54⟩ 0 ⟨188,216⟩ 2 (by decide +kernel) k
  dsimp only [Prog.at] at f g
  have core := Offset4Macro.rule _ hk
  rw [show 3*(17+18*k)-4=47+54*k by omega] at core
  rw [e] at l
  rw [show highZ.at t=27*z.at t-1 by dsimp [highZ,z,Prog.at];omega,e,
      show 27*(7+8*k)-1=188+216*k by omega] at r
  exact fun a => r (g (core (f (l a))))

def A := Q19Mask.A+Q19Mask.D*13
def D := Q19Mask.D*16
theorem price (t : Nat) : NewDown (org t) (j.at t) := by
  rw [show org t=A+D*t by
    unfold org Q19Mask.org Q19Mask.w u A D Q19Mask.A Q19Mask.D Rest28Shadow34.a ad;omega]
  exact AutoRank.sound weights522 ⟨A,D,j.a,j.d⟩ (by decide +kernel) t

theorem phase (t : Nat) : j.at t%2048=159 ∧ j.at t%27=24 := by
  dsimp [j,Prog.at];omega
theorem weight (t : Nat) : AutoRank.wt weights522 (j.at t)=1 := by
  have low : 1 ≤ AutoRank.wt weights522 (j.at t) := AutoRank.baseBound _ _
  have high := AutoRank.upper weights522 j.a j.d t
  rw [show AutoRank.high weights522 j.a j.d=1 by decide +kernel] at high
  exact Nat.le_antisymm high low
theorem paid (t : Nat) (get : Get (org t)) :
    Transfer (Q19Mask.firstP.at (u t)) ∧ Transfer (Q19Mask.mid.at (u t)) ∧ Transfer (j.at t) := by
  refine ⟨?_,?_,?_⟩
  · exact ShadowHeights.pay (p:=Q19Mask.firstP) (w:=u t) (by decide +kernel)
      (Q19Mask.price (p:=Q19Mask.firstP) (by decide +kernel) _) (by dsimp [Q19Mask.firstP,Prog.at];omega) (by decide +kernel) get
  · exact Q19Route.payExact (p:=Q19Mask.mid) (w:=u t) (by decide +kernel) (Q19Mask.apart _)
      (Q19Mask.price (p:=Q19Mask.mid) (by decide +kernel) _) (by dsimp [Q19Mask.mid,Prog.at];omega) (by decide +kernel) get


  · have ph := (phase t).1
    exact Q19Exact.payExact (p:=j) (w:=t) (by decide +kernel) (by decide +kernel)
      (price t) (by omega) (by decide +kernel) get

def sub (p : Prog) : Prog := ⟨p.at 13,p.d*16⟩
theorem subAt (p : Prog) (t : Nat) : (sub p).at t=p.at (u t) := by
  dsimp [sub,Prog.at,u]
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
open Q19Mask (entry goal firstP mid lower upper nine q lastP)
theorem link (t : Nat) (h : Guard t) (get : Get (org t)) :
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
  apply bridge t h
  apply b2
  apply p3
  apply b1
  exact e5 (p2 (e4 (e3 (e2 (p1 (e1 start))))))

theorem transfer (t : Nat) (h : Guard t) (get : Get (org t)) : Transfer (org t) :=
  Rest28Triple.route _ (link t h get) get

theorem result (t : Nat) (h : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t h⟩

theorem crt (v : Nat) : Guard (6303+8192*v) := by
  let k := 4313699752187994769368169966123776197265+5605786715566304647247007675975425805312*v
  have ek : z.at (6303+8192*v)=7+8*k := by dsimp [k,z,Prog.at];omega
  let a := 4852912221211494115539191211889248221924+6306510055012092728152883635472354030976*v
  have ha : 17+18*k=16*a+3 ∧ a%128=100 := by dsimp [k,a];omega
  let q := 9*a/2
  have hq : 9*a=2*q ∧ q%64=2 := by unfold q;omega
  refine ⟨k,ek,Or.inr ⟨a,ha.1,Or.inr ⟨q,by omega,0,q,by simp [Nat.add_comm],?_⟩⟩⟩
  simp only [Nat.pow_zero,Nat.one_mul]
  exact Or.inl hq.2

theorem family (v : Nat) (get : Get (org (6303+8192*v))) : Transfer (org (6303+8192*v)) :=
  transfer _ (crt v) get
end Q19Second
