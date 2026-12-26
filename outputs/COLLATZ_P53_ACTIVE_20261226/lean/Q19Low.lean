import Q19All
namespace Q19Low
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z j target highZ sub subAt paid)
open QAutomaton
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

def start (h : Nat) : State := ⟨h+3,-1⟩
def high (h d : Nat) := 3^(h+3)*d-1
def Word (h d : Nat) (bs : List Bool) :=
  Tracks (start h) d (high h d) bs ∧ run (start h) bs=hit
def Data (t h d : Nat) (bs : List Bool) :=
  (h=1 ∨ h=2) ∧ z.at t=2^h*d ∧ d%2=1 ∧ Word h d bs
def Guard (t : Nat) := ∃ h d bs, Data t h d bs
def Extra (t : Nat) := ∃ h d bs, Data t h d bs ∧ 3^h*d%4=1

theorem terminal {h d bs} (small : h=1 ∨ h=2) (odd : d%2=1) (g : Word h d bs) :
    Converges d → Converges (high h d) := by
  have rel : Rel (start h) d (high h d) := by
    rcases small with rfl|rfl <;> dsimp [Rel,start,high] <;> omega
  have eq := meet rel g.1 g.2
  exact fun a => (converges_shift (high h d) bs.length).mp
    (eq ▸ (converges_shift d bs.length).mpr a)

theorem direct {t h d bs} (data : Data t h d bs) :
    Converges (z.at t) → Converges (27*z.at t-1) := by
  obtain ⟨small,e,odd,g⟩ := data
  have core := terminal small odd g
  rw [e]
  unfold high at core
  rcases small with rfl|rfl
  · have l := shift_meet ⟨2,2⟩ 1 ⟨1,1⟩ 0 (by decide +kernel) (d-1)
    have r := shift_meet ⟨80,81⟩ 0 ⟨53,54⟩ 1 (by decide +kernel) (d-1)
    dsimp only [Prog.at] at l r
    rw [show 2+2*(d-1)=2^1*d by omega,show 1+1*(d-1)=d by omega] at l
    rw [show 80+81*(d-1)=3^(1+3)*d-1 by omega,show 53+54*(d-1)=27*(2^1*d)-1 by omega] at r
    exact fun a => r (core (l a))
  · have l := shift_meet ⟨4,4⟩ 2 ⟨1,1⟩ 0 (by decide +kernel) (d-1)
    have r := shift_meet ⟨242,243⟩ 0 ⟨107,108⟩ 2 (by decide +kernel) (d-1)
    dsimp only [Prog.at] at l r
    rw [show 4+4*(d-1)=2^2*d by omega,show 1+1*(d-1)=d by omega] at l
    rw [show 242+243*(d-1)=3^(2+3)*d-1 by omega,show 107+108*(d-1)=27*(2^2*d)-1 by omega] at r
    exact fun a => r (core (l a))

theorem bridge (t : Nat) (h : Guard t) : Converges (x.at t) → Converges (target.at t) := by
  obtain ⟨_,_,_,d⟩ := h
  have l := shift_meet x 2 z 0 (by decide +kernel) t
  have r := shift_meet highZ 0 target 2 (by decide +kernel) t
  rw [show highZ.at t=27*z.at t-1 by dsimp [highZ,z,Prog.at];omega] at r
  exact fun a => r (direct d (l a))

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

theorem extraGuard {t : Nat} (e : Extra t) : Guard t := by
  obtain ⟨h,d,bs,g,_⟩ := e
  exact ⟨h,d,bs,g⟩

theorem separate (t : Nat) (e : Extra t) :
    ¬Q19Pre.Guard t ∧ ¬Q19C1.Guard t ∧ ¬Q19All.Guard t := by
  obtain ⟨h,d,bs,⟨hs,eq,odd,_⟩,res⟩ := e
  have low : z.at t%8≠0 := by rcases hs with rfl|rfl <;> omega
  have ne : t%128≠74 := by dsimp [z,Prog.at] at low;omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨w,_,_,f,_⟩;unfold Q19Pre.T at f;omega
  · rintro ⟨w,_,_,_,f,_⟩;unfold Q19Pre.T at f;omega
  · rintro ⟨l,b,hl,f,g,lim⟩
    have le : l<3 := by
      by_cases a : l<3
      · exact a
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤l by omega)
      rw [Nat.pow_add,Nat.mul_assoc] at f
      omega
    have p : 3^l*b%16=3 := by
      rcases g with ⟨r,_⟩|⟨_,k⟩
      · exact r
      · have := lim (Q19C1.residue k);omega
    have ls : l=1 ∨ l=2 := by omega
    rcases hs with rfl|rfl <;> rcases ls with rfl|rfl <;> omega

private def check (a : State) (x y : Nat) : List Bool → Bool
  | [] => true
  | b::bs => decide (x%2=b.toNat) &&
    (if swap a b then check (step a b) (F y) (F x) bs
     else check (step a b) (F x) (F y) bs)
private theorem checked (bs : List Bool) (a : State) (x y : Nat) :
    check a x y bs=true ↔ Tracks a x y bs := by
  induction bs generalizing a x y with
  | nil => simp [check,Tracks]
  | cons b bs ih =>
    by_cases sw : swap a b <;> simp only [check,Tracks,sw,if_true,if_false,Bool.and_eq_true,decide_eq_true_eq,ih]

theorem propagate {h r : Nat} {bs : List Bool} (hs : h=1 ∨ h=2)
    (odd : r%2=1) (g : Word h r bs) (v : Nat) : Word h (r+2^bs.length*v) bs := by
  let D := 3^(h+3)
  have od : D%2=1 := by unfold D;rcases hs with rfl|rfl <;> decide
  obtain ⟨a,_,f⟩ := cylinder bs (start h) r 1 (high h r) D (by decide) od
  have z0 := f 0
  simp only [Nat.mul_zero,Nat.add_zero] at z0
  obtain ⟨i,ei⟩ := z0.mp g.1
  have ea : a=0 := by omega
  have tr := (f (2^bs.length*v)).mpr ⟨v,by rw [ea,Nat.zero_add]⟩
  have pos : 0<D*r := Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) (by omega)
  have eq : high h (r+2^bs.length*v)=high h r+D*(2^bs.length*v) := by
    change D*(r+2^bs.length*v)-1=D*r-1+D*(2^bs.length*v)
    rw [Nat.mul_add];omega
  rw [Nat.one_mul,←eq] at tr
  exact ⟨tr,g.2⟩

theorem crt {h r t : Nat} {bs : List Bool} (hs : h=1 ∨ h=2) (odd : r%2=1)
    (c : 3^h*r%4=1) (g : Word h r bs) (len : 2≤bs.length)
    (seed : z.at t=2^h*(r+2^bs.length*(z.at t/2^(h+bs.length)))) (v : Nat) :
    Extra (t+2^(h+bs.length)*v) := by
  let i := z.at t/2^(h+bs.length)+z.d*v
  have eq : z.at (t+2^(h+bs.length)*v)=2^h*(r+2^bs.length*i) := by
    have f : z.at (t+2^(h+bs.length)*v)=z.at t+z.d*(2^(h+bs.length)*v) := by
      dsimp only [Prog.at];rw [Nat.mul_add,Nat.add_assoc]
    rw [f]
    conv => lhs;lhs;rw [seed]
    unfold i
    conv => rhs;rw [Nat.mul_add (2^bs.length),← Nat.add_assoc r,Nat.mul_add (2^h)]
    rw [Nat.pow_add 2 h bs.length]
    congr 1
    ac_rfl
  refine ⟨h,r+2^bs.length*i,bs,⟨hs,eq,?_,propagate hs odd g i⟩,?_⟩
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le len
    rw [e,Nat.pow_add,Nat.mul_assoc];omega
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le len
    rw [e,Nat.pow_add,Nat.mul_assoc,Nat.mul_add (3^h),← Nat.mul_assoc (3^h) (2^2),
      Nat.mul_comm (3^h) (2^2),Nat.mul_assoc (2^2)]
    omega

theorem family81892 (v : Nat) : Extra (81892+131072*v) := by
  let bs := [true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,true]
  have g : Word 1 47671 bs := ⟨(checked _ _ _ _).mp (by unfold bs;decide +kernel),by unfold bs;decide +kernel⟩
  exact crt (h:=1) (t:=81892) (r:=47671) (by decide) (by decide) (by decide) g (by unfold bs;decide) (by unfold bs;decide +kernel) v

theorem family27924 (v : Nat) : Extra (27924+32768*v) := by
  let bs := [true,true,true,true,true,true,true,false,false,false,false,true,false,true]
  have g : Word 1 2431 bs := ⟨(checked _ _ _ _).mp (by unfold bs;decide +kernel),by unfold bs;decide +kernel⟩
  exact crt (h:=1) (t:=27924) (r:=2431) (by decide) (by decide) (by decide) g (by unfold bs;decide) (by unfold bs;decide +kernel) v

theorem family27670 (v : Nat) : Extra (27670+65536*v) := by
  let bs := [true,false,true,true,true,true,false,false,false,false,true,true,false,true]
  have g : Word 2 15721 bs := ⟨(checked _ _ _ _).mp (by unfold bs;decide +kernel),by unfold bs;decide +kernel⟩
  exact crt (h:=2) (t:=27670) (r:=15721) (by decide) (by decide) (by decide) g (by unfold bs;decide) (by unfold bs;decide +kernel) v
end Q19Low
