import ShadowBarrier
namespace EntryHeights
open TerrasClock VecinosResiduals GapSkewFast103 Frontier2047HostPartition
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
open Rest28Triple (Get)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

def D : Nat := 19383245667680019896796723
def M : Nat := 16334580866182086835901664
def Domain (w H : Nat) := ∃ B, m w=1+4^H*B ∧ 3^H*B%8388608=7219065
def Guard (w : Nat) := ∃ H, Domain w H
def period (H : Nat) := 4^H*8388608

theorem odd3 (H : Nat) : 3^H%2=1 := by
  induction H with
  | zero => decide
  | succ H ih => rw [Nat.pow_succ',Nat.mul_mod,ih]

theorem modEq {A d k u v : Nat} (odd : d%2=1)
    (hu : 2^k ∣ A+d*u) (hv : 2^k ∣ A+d*v) (_lt : u≤v) : 2^k ∣ v-u := by
  apply ShadowBarrier.cancelOdd odd
  rw [Nat.mul_sub,show d*v-d*u=A+d*v-(A+d*u) by omega]
  exact Nat.dvd_sub hv hu

theorem linearCRT (A d k : Nat) (odd : d%2=1) :
    ∃ r : Nat, r<2^k ∧ ∀ w, (2^k ∣ A+d*w ↔ ∃ u, w=r+2^k*u) := by
  obtain ⟨r,v,lt,e⟩ := ShadowBarrier.liftOdd A d k odd
  have hr : 2^k ∣ A+d*r := ⟨v,e⟩
  refine ⟨r,lt,?_⟩
  intro w
  constructor
  · intro h
    by_cases hw : r≤w
    · obtain ⟨u,eu⟩ := modEq odd hr h hw
      exact ⟨u,by omega⟩
    · have := Nat.le_of_dvd (show 0<r-w by omega) (modEq odd h hr (by omega))
      omega
  · rintro ⟨u,rfl⟩
    refine ⟨v+d*u,?_⟩
    rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add (2^k)]
    congr 1
    ac_rfl

theorem criterion (w H : Nat) :
    Domain w H ↔ period H ∣ 3^H*M+4^H*1169543+3^H*D*w := by
  have eq : 3^H*M+4^H*1169543+3^H*D*w=3^H*(M+D*w)+4^H*1169543 := by
    rw [Nat.mul_add (3^H),Nat.mul_assoc];omega
  rw [eq]
  unfold period
  have conv : ∀ B, m w=1+4^H*B ↔ M+D*w=4^H*B := by
    intro B; unfold M D m;omega
  have fac (B : Nat) (h : M+D*w=4^H*B) :
      3^H*(M+D*w)+4^H*1169543=4^H*(3^H*B+1169543) := by
    rw [h,Nat.mul_add (4^H)];congr 1;ac_rfl
  constructor
  · rintro ⟨B,h,mod⟩
    rw [fac B ((conv B).mp h)]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))
  · rintro ⟨v,hv⟩
    have div : 2^(2*H) ∣ 3^H*(M+D*w) := by
      rw [Nat.pow_mul]
      change 4^H ∣ _
      have ha : 4^H ∣ 3^H*(M+D*w)+4^H*1169543 := ⟨8388608*v,by rw [hv,Nat.mul_assoc (4^H)]⟩
      have hb := Nat.dvd_sub ha (show 4^H ∣ 4^H*1169543 from ⟨_,rfl⟩)
      simpa only [Nat.add_sub_cancel] using hb
    obtain ⟨B,h⟩ := ShadowBarrier.cancelOdd (odd3 H) _ div
    rw [Nat.pow_mul] at h
    change M+D*w=4^H*B at h
    rw [fac B h,Nat.mul_assoc (4^H) 8388608] at hv
    have hq := Nat.eq_of_mul_eq_mul_left (show 0<4^H by exact Nat.pow_pos (by decide)) hv
    exact ⟨B,(conv B).mpr h,by omega⟩

theorem crt (H : Nat) : ∃ r, r<period H ∧ ∀ w, Domain w H ↔ ∃ u, w=r+period H*u := by
  have odd : 3^H*D%2=1 := by rw [Nat.mul_mod,odd3,show D%2=1 by decide]
  obtain ⟨r,lt,line⟩ := linearCRT (3^H*M+4^H*1169543) _ (2*H+23) odd
  have he : 2^(2*H+23)=period H := by rw [Nat.pow_add,Nat.pow_mul]; rfl
  rw [he] at lt line
  exact ⟨r,lt,fun w => (criterion w H).trans (line w)⟩

theorem ordered {w H J : Nat} (x : Domain w H) (y : Domain w J) (lt : H<J) : False := by
  obtain ⟨B,e,h⟩ := x
  obtain ⟨C,f,_⟩ := y
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show H+1≤J from lt)
  rw [Nat.pow_add,Nat.pow_succ,Nat.mul_assoc (4^H) 4,Nat.mul_assoc (4^H)] at f
  have eq := Nat.eq_of_mul_eq_mul_left (show 0<4^H by exact Nat.pow_pos (by decide))
    (show 4^H*B=4^H*(4*4^v*C) by omega)
  rw [eq,show 3^H*(4*4^v*C)=4*(3^H*4^v*C) by ac_rfl] at h
  omega

theorem unique {w H J : Nat} (x : Domain w H) (y : Domain w J) : H=J := by
  rcases Nat.lt_trichotomy H J with h|h|h
  · exact (ordered x y h).elim
  · exact h
  · exact (ordered y x h).elim

theorem zero (w : Nat) : Domain w 0 ↔ ∃ u, w=3+8388608*u := by
  obtain ⟨r,lt,g⟩ := crt 0
  have h : Domain 3 0 := by rw [criterion];decide +kernel
  obtain ⟨v,hv⟩ := (g 3).mp h
  have e : period 0=8388608 := by decide
  rw [e] at hv g
  rw [show r=3 by omega] at g
  exact g w

def src : Prog := ⟨451191,524288⟩
def entry : Prog := ⟨16*src.a+10,16*src.d⟩
def goal : Prog := ⟨3*entry.a-2,3*entry.d⟩
def mid : Prog := ⟨6504499,7558272⟩
def lastP : Prog := ⟨3*mid.a-4,3*mid.d⟩
def low : Prog := ⟨2024055,14155776⟩
def high : Prog := ⟨6742647,14155776⟩

theorem nine (H B : Nat) (h : 4^H*B%9=0) : B%9=0 := by
  induction H with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using h
  | succ H ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    apply ih
    omega

theorem mod27 (v : Nat) : entry.at v % 27 = (22+5*(v%27))%27 := by
  change (7219066+8388608*v)%27=_
  rw [Nat.add_mod,Nat.mul_mod 8388608]
  exact (Nat.add_mod 22 (5*(v%27)) 27).symm

theorem reserve {w H B v : Nat} (e : m w=1+4^H*B) (p : 1+3^H*B=entry.at v) :
    (∃ i,src.at v=low.at i) ∨ (∃ i,src.at v=high.at i) := by
  have hb := nine H B (by unfold m at e;omega)
  have hp := mod27 v
  rw [← p] at hp
  cases H with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e hp
    have hm : m w%27=10 := by unfold m;omega
    rw [← e,hm] at hp
    clear e hm hb
    have hv : v%27=3 := by omega
    exact Or.inl ⟨v/27,by dsimp [src,low,Prog.at];omega⟩
  | succ H =>
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hb
    rw [hq,Nat.pow_succ',show 3*3^H*(9*q)=27*(3^H*q) by rw [show (27:Nat)=3*9 by decide];ac_rfl] at hp
    have hh : (1+27*(3^H*q))%27=1 := by omega
    rw [hh] at hp
    clear e hb hq hh
    have hv : v%27=12 := by omega
    exact Or.inr ⟨v/27,by dsimp [src,high,Prog.at];omega⟩

theorem price {w v : Nat} (h : entry.at v≤m w) : NewDown (a+ad*w) (src.at v) := by
  have hi := AutoRank.upper weights522 src.a src.d v
  rw [show AutoRank.high weights522 src.a src.d=1 by decide +kernel] at hi
  change AutoRank.wt weights522 (src.at v) ≤ 1 at hi
  have hi' := Nat.mul_le_mul_right (2*src.at v+1) hi
  have lo : 1 ≤ AutoRank.wt weights522 (a+ad*w) := AutoRank.baseBound _ _
  have lo' := Nat.mul_le_mul_right (2*(a+ad*w)+1) lo
  rw [Nat.one_mul] at hi' lo'
  have bound : 16*src.at v+10≤m w := by dsimp [entry,src,Prog.at] at h ⊢;omega
  have big : 1000*(m w+8)<a+ad*w := by unfold a ad m;omega
  unfold NewDown P53Balance.newRank AutoRank.rank
  omega

theorem paid {w H B v : Nat} (e : m w=1+4^H*B) (p : 1+3^H*B=entry.at v)
    (get : Get (a+ad*w)) : Transfer (src.at v) := by
  have le : 3^H*B ≤ 4^H*B := Nat.mul_le_mul_right B (Nat.pow_le_pow_left (by decide) H)
  have cost := price (w:=w) (v:=v) (by rw [← p,e];omega)
  rcases reserve e p with ⟨i,eq⟩|⟨i,eq⟩
  · rw [eq] at cost ⊢
    exact ShadowHeights.pay (by decide +kernel) cost
      (by dsimp [low,Prog.at];omega) (by decide +kernel) get
  · rw [eq] at cost ⊢
    exact ShadowHeights.pay (by decide +kernel) cost
      (by dsimp [high,Prog.at];omega) (by decide +kernel) get

theorem guard (u : Nat) : Offset4Macro.Guard (mid.at u) := by
  let b := mid.at u / 16
  have eb : mid.at u=16*b+3 ∧ b%8=3 := by dsimp [b,mid,Prog.at];omega
  let q := (9*b+1)/2
  have eq : 9*b+1=2*q ∧ (q+1)%4=3 := by unfold q;omega
  exact Or.inr ⟨b,eb.1,Or.inl ⟨q,eq.1,0,q+1,by simp,
    Or.inl (by simpa only [Nat.pow_zero,Nat.one_mul] using eq.2)⟩⟩

theorem link (u : Nat) (paidSrc : Transfer (src.at u)) :
    Converges (entry.at u) → Converges (3*entry.at u-2) := by
  have ex := shift_meet entry 4 (xp src) 0 (by decide +kernel) u
  have ey := shift_meet (yp src) 12 mid 0 (by decide +kernel) u
  have ez := shift_meet lastP 0 goal 16 (by decide +kernel) u
  rw [xp_at] at ex
  rw [yp_at] at ey
  rw [show lastP.at u=3*mid.at u-4 by dsimp [lastP,mid,Prog.at];omega] at ez
  rw [show 3*entry.at u-2=goal.at u by dsimp [entry,goal,src,Prog.at];omega]
  exact fun h => ez (Offset4Macro.rule _ (guard u) (ey (paidSrc (ex h))))

theorem transfer {w : Nat} (h : Guard w) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨H,B,e,hb⟩ := h
  let v := 3^H*B/8388608
  have eq : 1+3^H*B=entry.at v := by dsimp [entry,src,Prog.at,v];omega
  have c := link v (paid e eq get)
  apply Rest28Triple.route w _ get
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  rw [eq]
  exact c

theorem allHeights (H : Nat) :
    ∃ r, r<period H ∧ (∀ w, Domain w H ↔ ∃ u, w=r+period H*u) ∧
      ∀ u, let w := r+period H*u;
        LiveNow (a+ad*w) ∧ ¬K17FirstTwo.Candidate (a+ad*w) ∧
        (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨r,lt,h⟩ := crt H
  refine ⟨r,lt,h,?_⟩
  intro u
  have f := Rest28Mixed.fresh (r+period H*u)
  exact ⟨f.1,f.2,transfer ⟨H,(h _).mpr ⟨u,rfl⟩⟩⟩
end EntryHeights
