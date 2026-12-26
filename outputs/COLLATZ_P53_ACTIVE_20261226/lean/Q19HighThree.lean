import Q19AsyncRestore
namespace Q19HighThree
open Q19AsyncRestore (W cut atCut)
open Q19PairHeight (T low high d slice)
open TerrasClock
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z target highZ)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


def J : Prog := ⟨166289626516592607787734039979753128045,984280795051422489502903954080733200384⟩
def L : Prog := ⟨3367364936961000307701614309590000842963,19931686099791305412433805070134847307776⟩
def K : Prog := ⟨1182504010784658544268330950967133355003,6999330098143448814242872562351880536064⟩
def A : Prog := ⟨133181914010664562951089237830463900527,788313756876511591019110454434044253872⟩
def B : Prog := ⟨133181914010664562951089237830463900529,788313756876511591019110454434044253872⟩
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


def Guard (t : Nat) := ∃ q, t=10+64*q

theorem height (q : Nat) : z.at (10+64*q)%64=0 := by
  dsimp [z,Prog.at];omega

theorem phase (q : Nat) : J.at q%2048=109 ∧ L.at q%2048=211 ∧ K.at q%2048=1019 := by
  dsimp [J,L,K,Prog.at];omega

theorem down (q : Nat) : NewDown (org (T (1+8*q))) (J.at q) ∧
    NewDown (org (T (1+8*q))) (L.at q) ∧ NewDown (org (T (1+8*q))) (K.at q) :=
  ⟨price J 1 8 q (by decide +kernel), price L 1 8 q (by decide +kernel),
    price K 1 8 q (by decide +kernel)⟩

theorem paid (q : Nat) (get : Get (org (T (1+8*q)))) :
    Transfer (J.at q) ∧ Transfer (L.at q) ∧ Transfer (K.at q) := by
  obtain ⟨hj,hl,hk⟩ := phase q
  obtain ⟨a,b,c⟩ := down q
  exact ⟨Q19Exact.payExact (p:=J) (w:=q) (by decide +kernel) (by decide +kernel)
    a (by omega) (by decide +kernel) get,
    Q19Exact.payExact (p:=L) (w:=q) (by decide +kernel) (by decide +kernel)
    b (by omega) (by decide +kernel) get,
    Q19Exact.payExact (p:=K) (w:=q) (by decide +kernel) (by decide +kernel)
    c (by omega) (by decide +kernel) get⟩

theorem bridge (q : Nat) (get : Get (org (T (1+8*q)))) :
    Converges (low.at (1+8*q)) → Converges (high.at (1+8*q)) := by
  obtain ⟨j,l,k⟩ := paid q get
  have a := shift_meet (cut low 1 8) 0 A 1 (by decide +kernel) q
  have b := shift_meet A 0 (xp J) 13 (by decide +kernel) q
  have c := shift_meet (yp J) 17 (xp L) 15 (by decide +kernel) q
  have e := shift_meet (yp L) 11 (xp K) 19 (by decide +kernel) q
  have f := shift_meet (yp K) 19 B 0 (by decide +kernel) q
  have g := shift_meet B 0 (xp (cut W 1 8)) 7 (by decide +kernel) q
  have i := shift_meet (yp (cut W 1 8)) 8 (cut high 1 8) 0 (by decide +kernel) q
  simp only [xp_at,yp_at,atCut] at a b c e f g i
  intro start
  have mid := k (e (l (c (j (b (a start))))))
  exact i (Q19AsyncRestore.restore _ get (g (f mid)))

theorem transfer (t : Nat) (h : Guard t) (get : Get (org t)) : Transfer (org t) := by
  obtain ⟨q,rfl⟩ := h
  rw [show 10+64*q=T (1+8*q) by unfold T; omega] at get ⊢
  exact Q19AsyncRestore.complete _ get (bridge q get)

theorem result (t : Nat) (g : Guard t) :
    LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) :=
  ⟨(Rest28Mixed.fresh (Q19Mask.w (u t))).1,(Rest28Mixed.fresh (Q19Mask.w (u t))).2,transfer t g⟩


end Q19HighThree
