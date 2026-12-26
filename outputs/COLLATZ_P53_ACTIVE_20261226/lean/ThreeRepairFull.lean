import Third29
namespace ThreeRepairFull
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open NexoGapSixSmall (Trail one28 one29 trail_sound trail_mod3 trail_le)
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

private theorem price (p : Prog) (t org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (small : 4096*(2*p.at t+1)<729*(2*org+1)) : NewDown org (p.at t) := by
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bound := AutoRank.upper weights522 p.a p.d t
  rw [w] at bound
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bound
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))

def period : Nat := 4251528
def alt (r : Nat) : Bool := r%8 == 2 || r%8 == 4
def J (r : Nat) : Prog := ⟨(131072*r-24235)/6561,84934656⟩
def K (r : Nat) : Prog := ⟨(2097152*r-328711)/19683,452984832⟩
def L (r : Nat) : Prog := if alt r then ⟨(262144*r+10579)/2187,509607936⟩
  else ⟨(128*r-181)/243,2239488⟩
def A (r : Nat) : Prog := ⟨18*r-1,18*period⟩
def B (r : Nat) : Prog := ⟨18*r+1,18*period⟩
def left (r : Nat) : Prog := ⟨48*r-4,48*period⟩
def right (r : Nat) : Prog := ⟨48*r+2,48*period⟩

def Safe (r : Nat) (p : Prog) : Prop :=
  Q19Exact.checkLeaf p ∧ Q19Exact.separate p ∧
  Q19Exact.neq p 167 ∧ Q19Exact.neq p 1021 ∧ JointGate92V7Last22Guard.AvoidGate p.a p.d ∧
  AutoRank.high weights522 p.a p.d=1 ∧ p.a≤128*r ∧ p.d≤128*period
instance (r : Nat) (p : Prog) : Decidable (Safe r p) := by unfold Safe; infer_instance

def OK (r : Nat) : Prop :=
  0<r ∧ Safe r (J r) ∧ Safe r (K r) ∧ Safe r (L r) ∧
  meet (left r) 3 (A r) 0=true ∧ meet (A r) 0 (xp (J r)) 16=true ∧
  meet (yp (J r)) 0 (xp (K r)) 4=true ∧
  meet (yp (K r)) (if alt r then 15 else 14) (xp (L r)) (if alt r then 12 else 0)=true ∧
  meet (yp (L r)) (if alt r then 17 else 6) (B r) 0=true ∧
  meet (B r) 0 (right r) 3=true
instance (r : Nat) : Decidable (OK r) := by unfold OK; infer_instance

theorem pay {p : Prog} {r : Nat} (h : Safe r p) (pos : 0<r) (t org : Nat)
    (hb : 15000*(r+period*t) ≤ org) (get : Get org) : Transfer (p.at t) := by
  obtain ⟨ok,sep,a,b,gate,w,ha,hd⟩ := h
  have he := Nat.mul_le_mul_right t hd
  rw [Nat.mul_assoc] at he
  exact Q19Exact.payExact (p:=p) (w:=t) ok sep
    (price p t org w (by unfold Prog.at;omega))
    ⟨Q19Exact.notPhase t a,Q19Exact.notPhase t b⟩ gate get

theorem row (r t org : Nat) (h : OK r) (hb : 15000*(r+period*t) ≤ org) (get : Get org) :
    Converges (48*(r+period*t)+2-6) → Converges (48*(r+period*t)+2) := by
  obtain ⟨pos,sj,sk,sl,ha,hb1,hc,hd,he,hf⟩ := h
  have a := shift_meet _ _ _ _ ha t
  have b := shift_meet _ _ _ _ hb1 t
  have c := shift_meet _ _ _ _ hc t
  have d := shift_meet _ _ _ _ hd t
  have e := shift_meet _ _ _ _ he t
  have f := shift_meet _ _ _ _ hf t
  simp only [xp_at,yp_at] at b c d e
  rw [show 48*(r+period*t)+2-6=(left r).at t by dsimp [left,Prog.at];rw [Nat.mul_assoc];omega,
      show 48*(r+period*t)+2=(right r).at t by dsimp [right,Prog.at];rw [Nat.mul_assoc];omega]
  exact fun h0 => f (e (pay sl pos t org hb get (d (pay sk pos t org hb get
    (c (pay sj pos t org hb get (b (a h0))))))))

namespace All28
def Guard (s : Nat) := ∃ a b c e d : Nat,
    Trail s a ∧ s%3=2 ∧ 
    32*b=27*a+76 ∧ 32*c=27*b+76 ∧ 32*e=27*c+76 ∧ 32*(48*d+2)=27*e+76 ∧
    a%32=28 ∧ b%32=28 ∧ c%32=28 ∧ e%32=28

theorem suffix_eq (a b c e d : Nat) (h1 : 32*b=27*a+76)
    (h2 : 32*c=27*b+76) (h3 : 32*e=27*c+76) (h4 : 32*(48*d+2)=27*e+76) :
    50331648*d+2097152=531441*a+7860452 := by
  have h12 : 1024*c=729*a+4484 := by
    calc
      1024*c = 32*(32*c) := by rw [←Nat.mul_assoc]
      _ = 32*(27*b+76) := by rw [h2]
      _ = 27*(32*b)+2432 := by simp only [Nat.mul_add, ←Nat.mul_assoc] <;> rfl
      _ = 27*(27*a+76)+2432 := by rw [h1]
      _ = 729*a+4484 := by simp only [Nat.mul_add, ←Nat.mul_assoc, Nat.add_assoc] <;> rfl
  have h123 : 32768*e=19683*a+198892 := by
    calc
      32768*e = 1024*(32*e) := by rw [←Nat.mul_assoc]
      _ = 1024*(27*c+76) := by rw [h3]
      _ = 27*(1024*c)+77824 := by simp only [Nat.mul_add, ←Nat.mul_assoc] <;> rfl
      _ = 27*(729*a+4484)+77824 := by rw [h12]
      _ = 19683*a+198892 := by simp only [Nat.mul_add, ←Nat.mul_assoc, Nat.add_assoc] <;> rfl
  calc
    50331648*d+2097152 = 32768*(32*(48*d+2)) := by simp only [Nat.mul_add,←Nat.mul_assoc] <;> rfl
    _ = 32768*(27*e+76) := by rw [h4]
    _ = 27*(32768*e)+2490368 := by simp only [Nat.mul_add,←Nat.mul_assoc] <;> rfl
    _ = 27*(19683*a+198892)+2490368 := by rw [h123]
    _ = 531441*a+7860452 := by simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] <;> rfl


def D (t : Nat) := 385295+531441*t
theorem residue (w v : Nat) (q : 16777216*w=531441*v+2275394) :
    w%531441=385295 := by
  have z : w+531441*(4098799*w)=129835*2275394+531441*(129835*v) := by omega
  have m := congrArg (fun x : Nat => x%531441) z
  change (w+531441*(4098799*w))%531441=(129835*2275394+531441*(129835*v))%531441 at m
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at m
  exact m.trans (by decide)

theorem crt (a d : Nat) (ha : a%3=2)
    (eq : 50331648*d+2097152=531441*a+7860452) : ∃ t, d=D t := by
  have av : a=3*(a/3)+2 := by omega
  have hz : 16777216*d=531441*(a/3)+2275394 := by
    generalize a/3=v at av ⊢
    rw [av] at eq
    have e : 3*(16777216*d)+2097152=3*(531441*v+2275394)+2097152 := by
      simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] at eq ⊢
      exact eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (Nat.add_right_cancel e)
  have hm := Nat.mod_add_div d 531441
  rw [residue _ _ hz] at hm
  exact ⟨d/531441,hm.symm⟩

theorem table (i : Nat) (hi : i<8) : OK (D i) := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem terminal (t org : Nat) (hb : 15000*D t ≤ org) (get : Get org) :
    Converges (48*D t+2-6) → Converges (48*D t+2) := by
  have e : D t=D (t%8)+period*(t/8) := by unfold D period;omega
  rw [e] at hb ⊢
  exact row _ _ org (table _ (Nat.mod_lt _ (by decide))) hb get

theorem budget (a d : Nat) (h : 50331648*d+2097152=531441*a+7860452) (hp : 385295≤d) :
    15000*d ≤ 174*a := by
  have eq : 531441*a+5763300=50331648*d := by omega
  have mul : 531441*(15000*d)+174*5763300 ≤ 174*(50331648*d) := by
    clear h eq
    omega
  rw [←eq,Nat.mul_add] at mul
  have hm := Nat.le_of_add_le_add_right mul
  have hm' : 531441*(15000*d) ≤ 531441*(174*a) := by
    simpa only [←Nat.mul_assoc, Nat.mul_comm 174 531441] using hm
  exact Nat.le_of_mul_le_mul_left hm' (by decide)

theorem bridge (s org : Nat) (g : Guard s) (ho : 174*s ≤ org) (get : Get org) :
    Converges (s-6) → Converges s := by
  obtain ⟨a,b,c,e,d,tr,hs,h1,h2,h3,h4,ra,rb,rc,re⟩ := g
  have eq := suffix_eq a b c e d h1 h2 h3 h4
  obtain ⟨t,rfl⟩ := crt a d (trail_mod3 tr hs) eq
  have hb := budget a (D t) eq (Nat.le_add_right _ _)
  have pay := terminal t org (Nat.le_trans hb (Nat.le_trans (Nat.mul_le_mul_left 174 (trail_le tr)) ho)) get
  have l := trail_sound tr
  have x := trail_sound (one28 _ _ ra h1)
  have y := trail_sound (one28 _ _ rb h2)
  have z := trail_sound (one28 _ _ rc h3)
  have w := trail_sound (one28 _ _ re h4)
  intro start
  have endL := w.1.mp (z.1.mp (y.1.mp (x.1.mp (l.1.mp ((Third29.cv _).mpr start)))))
  have endR := (Third29.cv _).mpr (pay ((Third29.cv _).mp endL))
  exact (Third29.cv _).mp (l.2.mpr (x.2.mpr (y.2.mpr (z.2.mpr (w.2.mpr endR)))))

end All28
namespace One29
def Guard (s : Nat) := ∃ a b c e d : Nat,
    Trail s a ∧ s%3=2 ∧ 
    32*b=27*a+49 ∧ 32*c=27*b+76 ∧ 32*e=27*c+76 ∧ 32*(48*d+2)=27*e+76 ∧
    a%32=29 ∧ b%32=28 ∧ c%32=28 ∧ e%32=28

theorem suffix_eq (a b c e d : Nat) (h1 : 32*b=27*a+49)
    (h2 : 32*c=27*b+76) (h3 : 32*e=27*c+76) (h4 : 32*(48*d+2)=27*e+76) :
    50331648*d+2097152=531441*a+7329011 := by
  have h12 : 1024*c=729*a+3755 := by
    calc
      1024*c = 32*(32*c) := by rw [←Nat.mul_assoc]
      _ = 32*(27*b+76) := by rw [h2]
      _ = 27*(32*b)+2432 := by simp only [Nat.mul_add, ←Nat.mul_assoc] <;> rfl
      _ = 27*(27*a+49)+2432 := by rw [h1]
      _ = 729*a+3755 := by simp only [Nat.mul_add, ←Nat.mul_assoc, Nat.add_assoc] <;> rfl
  have h123 : 32768*e=19683*a+179209 := by
    calc
      32768*e = 1024*(32*e) := by rw [←Nat.mul_assoc]
      _ = 1024*(27*c+76) := by rw [h3]
      _ = 27*(1024*c)+77824 := by simp only [Nat.mul_add, ←Nat.mul_assoc] <;> rfl
      _ = 27*(729*a+3755)+77824 := by rw [h12]
      _ = 19683*a+179209 := by simp only [Nat.mul_add, ←Nat.mul_assoc, Nat.add_assoc] <;> rfl
  calc
    50331648*d+2097152 = 32768*(32*(48*d+2)) := by simp only [Nat.mul_add,←Nat.mul_assoc] <;> rfl
    _ = 32768*(27*e+76) := by rw [h4]
    _ = 27*(32768*e)+2490368 := by simp only [Nat.mul_add,←Nat.mul_assoc] <;> rfl
    _ = 27*(19683*a+179209)+2490368 := by rw [h123]
    _ = 531441*a+7329011 := by simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] <;> rfl


def D (t : Nat) := 208148+531441*t
theorem residue (w v : Nat) (q : 16777216*w=531441*v+2098247) :
    w%531441=208148 := by
  have z : w+531441*(4098799*w)=129835*2098247+531441*(129835*v) := by omega
  have m := congrArg (fun x : Nat => x%531441) z
  change (w+531441*(4098799*w))%531441=(129835*2098247+531441*(129835*v))%531441 at m
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at m
  exact m.trans (by decide)

theorem crt (a d : Nat) (ha : a%3=2)
    (eq : 50331648*d+2097152=531441*a+7329011) : ∃ t, d=D t := by
  have av : a=3*(a/3)+2 := by omega
  have hz : 16777216*d=531441*(a/3)+2098247 := by
    generalize a/3=v at av ⊢
    rw [av] at eq
    have e : 3*(16777216*d)+2097152=3*(531441*v+2098247)+2097152 := by
      simp only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc] at eq ⊢
      exact eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<3) (Nat.add_right_cancel e)
  have hm := Nat.mod_add_div d 531441
  rw [residue _ _ hz] at hm
  exact ⟨d/531441,hm.symm⟩

theorem table (i : Nat) (hi : i<8) : OK (D i) := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem terminal (t org : Nat) (hb : 15000*D t ≤ org) (get : Get org) :
    Converges (48*D t+2-6) → Converges (48*D t+2) := by
  have e : D t=D (t%8)+period*(t/8) := by unfold D period;omega
  rw [e] at hb ⊢
  exact row _ _ org (table _ (Nat.mod_lt _ (by decide))) hb get

theorem budget (a d : Nat) (h : 50331648*d+2097152=531441*a+7329011) (hp : 208148≤d) :
    15000*d ≤ 174*a := by
  have eq : 531441*a+5231859=50331648*d := by omega
  have mul : 531441*(15000*d)+174*5231859 ≤ 174*(50331648*d) := by
    clear h eq
    omega
  rw [←eq,Nat.mul_add] at mul
  have hm := Nat.le_of_add_le_add_right mul
  have hm' : 531441*(15000*d) ≤ 531441*(174*a) := by
    simpa only [←Nat.mul_assoc, Nat.mul_comm 174 531441] using hm
  exact Nat.le_of_mul_le_mul_left hm' (by decide)

theorem bridge (s org : Nat) (g : Guard s) (ho : 174*s ≤ org) (get : Get org) :
    Converges (s-6) → Converges s := by
  obtain ⟨a,b,c,e,d,tr,hs,h1,h2,h3,h4,ra,rb,rc,re⟩ := g
  have eq := suffix_eq a b c e d h1 h2 h3 h4
  obtain ⟨t,rfl⟩ := crt a d (trail_mod3 tr hs) eq
  have hb := budget a (D t) eq (Nat.le_add_right _ _)
  have pay := terminal t org (Nat.le_trans hb (Nat.le_trans (Nat.mul_le_mul_left 174 (trail_le tr)) ho)) get
  have l := trail_sound tr
  have x := trail_sound (one29 _ _ ra h1)
  have y := trail_sound (one28 _ _ rb h2)
  have z := trail_sound (one28 _ _ rc h3)
  have w := trail_sound (one28 _ _ re h4)
  intro start
  have endL := w.1.mp (z.1.mp (y.1.mp (x.1.mp (l.1.mp ((Third29.cv _).mpr start)))))
  have endR := (Third29.cv _).mpr (pay ((Third29.cv _).mp endL))
  exact (Third29.cv _).mp (l.2.mpr (x.2.mpr (y.2.mpr (z.2.mpr (w.2.mpr endR)))))

end One29
end ThreeRepairFull
