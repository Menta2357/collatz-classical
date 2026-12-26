import Q19Source497
namespace Q19H3Pair
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z target highZ)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def T (v : Nat) := 25730+32768*v
def Guard (t : Nat) := ∃ v, t=T v
def Extra (t : Nat) := Guard t ∧ ¬ Q19Source497.Guard t
def left : Prog := ⟨593586201206710508365150890879261612048549,
                     755927650599492471938230236734003097894912⟩
def right : Prog := ⟨9*left.a+6,9*left.d⟩
def d : Prog := ⟨17607598497708820011319783506306222134741,
                  22423146862265218588988030703901703221248⟩
def low : Prog := ⟨27*d.a-1,27*d.d⟩
def high : Prog := ⟨729*d.a-1,729*d.d⟩
def slice (p : Prog) : Prog := ⟨p.at 25730,p.d*32768⟩

theorem shape (v : Nat) : z.at (T v)=8*d.at v ∧ d.at v%4096=1493 ∧
    243*left.at v+865=8192*d.at v ∧ right.at v=9*left.at v+6 := by
  dsimp [T,z,d,left,right,Prog.at];omega

theorem guard_iff (t : Nat) : Guard t ↔ z.at t%32768=11944 := by
  unfold Guard T
  dsimp [z,Prog.at]
  constructor
  · rintro ⟨v,rfl⟩;omega
  · intro h
    have eq : (19803*(4447950888315389713045879700064215938+
        5474401089420219382077155933569751763*t))%32768=7608 := by
      rw [Nat.mul_mod,h]
    clear h
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_mod,
        Nat.mul_mod (19803*5474401089420219382077155933569751763) t,
        show (19803*5474401089420219382077155933569751763)%32768=1 by decide,
        Nat.one_mul,Nat.mod_mod,
        show (19803*4447950888315389713045879700064215938)%32768=14646 by decide] at eq
    exact ⟨t/32768,by omega⟩

theorem delta (v : Nat) : Extra (T v) ↔ v%8≠4 := by
  unfold Extra Q19Source497.Guard Q19Source497.T
  constructor
  · rintro ⟨_,h⟩ e; exact h ⟨v/8,by unfold T;omega⟩
  · intro h
    refine ⟨⟨v,rfl⟩,?_⟩
    rintro ⟨k,e⟩;unfold T at e;omega

theorem phase (v : Nat) : left.at v%2048=165 ∧ right.at v%2048=1491 := by
  dsimp [left,right,Prog.at];omega

private theorem price (p : Prog) (v : Nat)
    (ok : AutoRank.check weights522 ⟨Q19Second.A+Q19Second.D*25730,Q19Second.D*32768,p.a,p.d⟩=true) :
    NewDown (org (T v)) (p.at v) := by
  let A := Q19Second.A+Q19Second.D*25730
  let D := Q19Second.D*32768
  rw [show org (T v)=A+D*v by
    unfold org Q19Mask.org Q19Mask.w u T A D Q19Second.A Q19Second.D Q19Mask.A
      Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
    omega]
  exact AutoRank.sound weights522 ⟨A,D,p.a,p.d⟩ ok v

theorem down (v : Nat) : NewDown (org (T v)) (left.at v) ∧ NewDown (org (T v)) (right.at v) :=
  ⟨price left v (by decide +kernel),price right v (by decide +kernel)⟩

theorem paid (v : Nat) (get : Get (org (T v))) :
    Transfer (left.at v) ∧ Transfer (right.at v) := by
  obtain ⟨p,q⟩ := phase v
  exact ⟨Q19Exact.payExact (p:=left) (w:=v) (by decide +kernel) (by decide +kernel)
    (down v).1 (by omega) (by decide +kernel) get,
    Q19Exact.payExact (p:=right) (w:=v) (by decide +kernel) (by decide +kernel)
    (down v).2 (by omega) (by decide +kernel) get⟩

private theorem atSlice (p : Prog) (v : Nat) : (slice p).at v=p.at (T v) := by
  simp only [slice,Prog.at,T,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem center (v : Nat) : Y (left.at v)=X (right.at v) := by
  dsimp [Y,X,left,right,Prog.at];omega

theorem bridge (v : Nat) (get : Get (org (T v))) :
    Converges (x.at (T v)) → Converges (target.at (T v)) := by
  obtain ⟨p,q⟩ := paid v get
  have f := shift_meet x 2 z 0 (by decide +kernel) (T v)
  have g := shift_meet (slice z) 3 d 0 (by decide +kernel) v
  have a := shift_meet d 0 (xp left) 13 (by decide +kernel) v
  have l := shift_meet (yp right) 13 low 0 (by decide +kernel) v
  have term := shift_meet low 12 high 12 (by decide +kernel) v
  have r := shift_meet high 0 (slice highZ) 3 (by decide +kernel) v
  have b := shift_meet highZ 0 target 2 (by decide +kernel) (T v)
  rw [atSlice] at g r
  rw [xp_at] at a
  rw [yp_at] at l
  intro start
  have mid := p (a (g (f start)))
  rw [center] at mid
  exact b (r (term (l (q mid))))

theorem family (v : Nat) (get : Get (org (T v))) : Transfer (org (T v)) :=
  Q19Last.transfer_of_bridge _ get (bridge v get)

theorem transfer (t : Nat) (g : Guard t) (get : Get (org t)) : Transfer (org t) := by
  obtain ⟨v,rfl⟩ := g
  exact family v get

theorem result (t : Nat) (g : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t g⟩
end Q19H3Pair
