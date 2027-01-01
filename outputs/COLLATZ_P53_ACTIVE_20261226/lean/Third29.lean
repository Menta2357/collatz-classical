import Q19AsyncRestore
import GapSixSmallSuffix
namespace Third29
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open NexoGapSixSmall (Trail one29 trail_sound trail_mod3 trail_le)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem iterEq (k n : Nat) : NexoGapSixSmall.iter k n = orbit n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [NexoGapSixSmall.iter,ih,show k+1=1+k by omega,orbit_add]
    apply congrArg (fun x => orbit x k)
    change NexoGapSixSmall.F n = shortcut n
    unfold NexoGapSixSmall.F shortcut
    split <;> (try split) <;> omega

theorem cv (n : Nat) : NexoGapSixSmall.C n ↔ Converges n := by
  unfold NexoGapSixSmall.C Converges
  simp only [iterEq]

def Guard (s : Nat) := ∃ a b c d : Nat,
    Trail s a ∧ s%3=2 ∧ d%2=0 ∧
    32*b=27*a+49 ∧ 32*c=27*b+49 ∧ 32*(48*d+2)=27*c+49 ∧
    a%32=29 ∧ b%32=29 ∧ c%32=29

def D (u : Nat) := 12056+39366*u
def j : Prog := ⟨23121363,75497472⟩
def k : Prog := ⟨60211,196608⟩
def A : Prog := ⟨18*12056-1,18*39366⟩
def B : Prog := ⟨18*12056+1,18*39366⟩
def left : Prog := ⟨48*12056-4,48*39366⟩
def right : Prog := ⟨48*12056+2,48*39366⟩

theorem suffix_eq (a b c d : Nat) (h1 : 32*b=27*a+49)
    (h2 : 32*c=27*b+49) (h3 : 32*(48*d+2)=27*c+49) :
    1572864*d+65536=19683*a+128233 := by
  have ab : 1024*c=729*a+2891 := by clear h3; omega
  clear h1 h2
  omega

theorem residue (w v : Nat) (q : 1048576*w=19683*v+34021) : w%19683=6028 := by
  have z : w+9038*34021+19683*(9038*v)=19683*(481483*w) := by omega
  have m := congrArg (fun x : Nat => x%19683) z
  change (w+9038*34021+19683*(9038*v))%19683 = (19683*(481483*w))%19683 at m
  rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right, Nat.add_mod] at m
  rw [show (9038*34021)%19683=13655 by decide] at m
  have hw := Nat.mod_lt w (by decide : 0<19683)
  clear q z
  omega

theorem crt (a d : Nat) (ha : a%3=2) (hd : d%2=0)
    (eq : 1572864*d+65536=19683*a+128233) : ∃ t, d=D t := by
  have hz : 1048576*(d/2)=19683*(a/3)+34021 := by omega
  have h := residue _ _ hz
  have hm := Nat.mod_add_div (d/2) 19683
  rw [h] at hm
  refine ⟨d/2/19683,?_⟩
  unfold D
  clear ha eq hz
  omega

theorem identities (t : Nat) :
    2187*j.at t+108143=4194304*D t ∧ 6561*k.at t+6637=32768*D t := by
  dsimp [j,k,D,Prog.at];omega

private theorem price (p : Prog) (t org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (small : 4096*(2*p.at t+1)<729*(2*org+1)) : NewDown org (p.at t) := by
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bound := AutoRank.upper weights522 p.a p.d t
  rw [w] at bound
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bound
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi)
    (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))

theorem paid (t org : Nat) (hb : 12000*D t ≤ org) (get : Get org) :
    Transfer (j.at t) ∧ Transfer (k.at t) := by
  unfold D at hb
  have hj := Q19Exact.payExact (p:=j) (w:=t) (by decide +kernel) (by decide +kernel)
    (price j t org (by decide +kernel) (by dsimp [j,Prog.at];omega))
    (by dsimp [j,Prog.at];omega) (by decide +kernel) get
  have hk := Q19Exact.payExact (p:=k) (w:=t) (by decide +kernel) (by decide +kernel)
    (price k t org (by decide +kernel) (by dsimp [k,Prog.at];omega))
    (by dsimp [k,Prog.at];omega) (by decide +kernel) get
  exact ⟨hj,hk⟩

theorem terminal (t org : Nat) (hb : 12000*D t ≤ org) (get : Get org) :
    Converges (48*D t+2-6) → Converges (48*D t+2) := by
  obtain ⟨hj,hk⟩ := paid t org hb get
  have a := shift_meet left 3 A 0 (by decide +kernel) t
  have b := shift_meet A 2 (xp j) 23 (by decide +kernel) t
  have c := shift_meet (yp j) 16 (xp k) 9 (by decide +kernel) t
  have e := shift_meet (yp k) 14 B 0 (by decide +kernel) t
  have f := shift_meet B 0 right 3 (by decide +kernel) t
  simp only [xp_at,yp_at] at b c e
  rw [show 48*D t+2-6=left.at t by dsimp [D,left,Prog.at];omega,
      show 48*D t+2=right.at t by dsimp [D,right,Prog.at];omega]
  exact fun h => f (e (hk (c (hj (b (a h))))))

theorem budget (a d : Nat) (h : 1572864*d+65536=19683*a+128233) (hp : 12056≤d) :
    12000*d ≤ 174*a := by omega

theorem bridge (s org : Nat) (g : Guard s) (ho : 174*s ≤ org) (get : Get org) :
    Converges (s-6) → Converges s := by
  obtain ⟨a,b,c,d,tr,hs,hd,h1,h2,h3,ra,rb,rc⟩ := g
  have eq := suffix_eq a b c d h1 h2 h3
  obtain ⟨t,rfl⟩ := crt a d (trail_mod3 tr hs) hd eq
  have hb := budget a (D t) eq (by unfold D;omega)
  have pay := terminal t org (Nat.le_trans hb (Nat.le_trans
    (Nat.mul_le_mul_left 174 (trail_le tr)) ho)) get
  have l := trail_sound tr
  have x := trail_sound (one29 _ _ ra h1)
  have y := trail_sound (one29 _ _ rb h2)
  have z := trail_sound (one29 _ _ rc h3)
  intro start
  have endL := z.1.mp (y.1.mp (x.1.mp (l.1.mp ((cv _).mpr start))))
  have endR := (cv _).mpr (pay ((cv _).mp endL))
  exact (cv _).mp (l.2.mpr (x.2.mpr (y.2.mpr (z.2.mpr endR))))

end Third29
