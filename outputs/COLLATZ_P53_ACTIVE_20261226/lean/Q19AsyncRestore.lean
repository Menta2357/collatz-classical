import Q19PairHeight
namespace Q19AsyncRestore
open Q19PairHeight (T low high d slice)
open TerrasClock
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z target highZ)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


def W : Prog := ⟨6082667878382549521856865804327395343,17301810850513285948293233567825388288⟩
def U : Prog := ⟨36496007270295297131141194825964372062,103810865103079715689759401406952329728⟩
def V : Prog := ⟨1751808348974174262294777351646289859010,4982921524947826353108451267533711826944⟩
def L : Prog := ⟨230690811387545581865978910504861216001,656187196700948326335269302720488800256⟩
def M : Prog := ⟨3114325953731865355190715291815626416021,8858527155462802405526135586726598803456⟩
def J40 : Prog := ⟨883602550840813015370945045154762141811,5605786715566304647247007675975425805312⟩
def J11 : Prog := ⟨785610348936114779812329740201626666045,2214631788865700601381533896681649700864⟩
def J35 : Prog := ⟨2446584190585390230848480162712863941693,4429263577731401202763067793363299401728⟩

def cut (p : Prog) (a b : Nat) : Prog := ⟨p.at a,p.d*b⟩
theorem atCut (p : Prog) (a b n : Nat) : (cut p a b).at n=p.at (a+b*n) := by
  simp only [cut,Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

private theorem price (p : Prog) (a b n : Nat)
    (ok : AutoRank.check weights522 ⟨Q19Second.A+Q19Second.D*(2+8*a),Q19Second.D*(8*b),p.a,p.d⟩=true) :
    NewDown (org (T (a+b*n))) (p.at n) := by
  let A := Q19Second.A+Q19Second.D*(2+8*a)
  let D := Q19Second.D*(8*b)
  rw [show org (T (a+b*n))=A+D*n by
    unfold org Q19Mask.org Q19Mask.w u T A D Q19Second.A Q19Second.D Q19Mask.A
      Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]]
  exact AutoRank.sound weights522 ⟨A,D,p.a,p.d⟩ ok n

theorem down (v : Nat) : NewDown (org (T v)) (L.at v) ∧ NewDown (org (T v)) (M.at v) := by
  simpa only [Nat.one_mul,Nat.zero_add] using
    And.intro (price L 0 1 v (by decide +kernel)) (price M 0 1 v (by decide +kernel))

theorem restore (v : Nat) (get : Get (org (T v))) : Transfer (W.at v) := by
  have l := Q19Exact.payExact (p:=L) (w:=v) (by decide +kernel) (by decide +kernel)
    (down v).1 (by dsimp [L,Prog.at];omega) (by decide +kernel) get
  have m := Q19Exact.payExact (p:=M) (w:=v) (by decide +kernel) (by decide +kernel)
    (down v).2 (by dsimp [M,Prog.at];omega) (by decide +kernel) get
  have a := shift_meet (xp W) 1 (xp U) 2 (by decide +kernel) v
  have b := shift_meet (xp U) 7 (xp L) 16 (by decide +kernel) v
  have c := shift_meet (yp L) 12 (yp U) 3 (by decide +kernel) v
  have e := shift_meet (yp U) 0 (xp V) 4 (by decide +kernel) v
  have f := shift_meet (xp V) 6 (xp M) 10 (by decide +kernel) v
  have g := shift_meet (yp M) 15 (yp V) 11 (by decide +kernel) v
  have i := shift_meet (yp V) 10 (yp W) 5 (by decide +kernel) v
  simp only [xp_at,yp_at] at a b c e f g i
  exact fun start => i (g (m (f (e (c (l (b (a start))))))))

theorem core40 (n : Nat) (get : Get (org (T (40+256*n)))) :
    Converges (low.at (40+256*n)) → Converges (high.at (40+256*n)) := by
  have pay := Q19Exact.payExact (p:=J40) (w:=n) (by decide +kernel) (by decide +kernel)
    (price J40 40 256 n (by decide +kernel)) (by dsimp [J40,Prog.at];omega) (by decide +kernel) get
  have a := shift_meet (cut low 40 256) 0 (xp J40) 2 (by decide +kernel) n
  have b := shift_meet (yp J40) 10 (xp (cut W 40 256)) 16 (by decide +kernel) n
  have c := shift_meet (yp (cut W 40 256)) 8 (cut high 40 256) 0 (by decide +kernel) n
  simp only [xp_at,yp_at,atCut] at a b c
  exact fun start => c (restore _ get (b (pay (a start))))

theorem core11 (n : Nat) (get : Get (org (T (11+32*n)))) :
    Converges (low.at (11+32*n)) → Converges (high.at (11+32*n)) := by
  have pay := Q19Exact.payExact (p:=J11) (w:=n) (by decide +kernel) (by decide +kernel)
    (price J11 11 32 n (by decide +kernel)) (by dsimp [J11,Prog.at];omega) (by decide +kernel) get
  have a := shift_meet (cut low 11 32) 0 (xp J11) 10 (by decide +kernel) n
  have b := shift_meet (yp J11) 15 (xp (cut W 11 32)) 13 (by decide +kernel) n
  have c := shift_meet (yp (cut W 11 32)) 8 (cut high 11 32) 0 (by decide +kernel) n
  simp only [xp_at,yp_at,atCut] at a b c
  exact fun start => c (restore _ get (b (pay (a start))))

theorem core35 (n : Nat) (get : Get (org (T (35+64*n)))) :
    Converges (low.at (35+64*n)) → Converges (high.at (35+64*n)) := by
  have pay := Q19Exact.payExact (p:=J35) (w:=n) (by decide +kernel) (by decide +kernel)
    (price J35 35 64 n (by decide +kernel)) (by dsimp [J35,Prog.at];omega) (by decide +kernel) get
  have a := shift_meet (cut low 35 64) 0 (xp J35) 10 (by decide +kernel) n
  have b := shift_meet (yp J35) 16 (xp (cut W 35 64)) 14 (by decide +kernel) n
  have c := shift_meet (yp (cut W 35 64)) 8 (cut high 35 64) 0 (by decide +kernel) n
  simp only [xp_at,yp_at,atCut] at a b c
  exact fun start => c (restore _ get (b (pay (a start))))

private theorem atSlice (p : Prog) (v : Nat) : (slice p).at v=p.at (T v) := by
  simp only [slice,Prog.at,T,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]


theorem complete (v : Nat) (get : Get (org (T v)))
    (core : Converges (low.at v) → Converges (high.at v)) : Transfer (org (T v)) := by
  apply Q19Last.transfer_of_bridge _ get
  have f := shift_meet x 2 z 0 (by decide +kernel) (T v)
  have g := shift_meet (slice z) 3 d 0 (by decide +kernel) v
  have r := shift_meet high 0 (slice highZ) 3 (by decide +kernel) v
  have b := shift_meet highZ 0 target 2 (by decide +kernel) (T v)
  rw [atSlice] at g r

  exact fun a => b (r (core (Q19PairHeight.pair v get (g (f a)))))

def Guard (t : Nat) := (∃ n, t=T (40+256*n)) ∨ (∃ n, t=T (11+32*n)) ∨ (∃ n, t=T (35+64*n))

theorem transfer (t : Nat) (g : Guard t) (get : Get (org t)) : Transfer (org t) := by
  rcases g with ⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl⟩
  · exact complete _ get (core40 n get)
  · exact complete _ get (core11 n get)
  · exact complete _ get (core35 n get)

theorem result (t : Nat) (g : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t g⟩


theorem controls : ¬Q19PairHeight.Hit (27*(z.at 322/8)) ∧
    ¬Q19PairHeight.Hit (81*(z.at 90/16)) ∧ ¬Q19PairHeight.Hit (81*(z.at 282/16)) := by
  decide +kernel
end Q19AsyncRestore
