import ShadowBurdaDyadicSingleOddEvenEndAllV3
namespace ShadowBurdaDyadicMultiOdd
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicSingleOdd (oddStep)
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem normalize (k j u p c : Nat) (hj : j<k) (odd : u%2=1)
    (E : 3*u+1=2^(k-j)*p) :
    (Converges (2^j*u) ↔ Converges p) ∧
    (Converges (2^j*u+c*2^k) ↔ Converges (p+3*c)) := by
  let m:=k-j-1
  have pow : (2:Nat)^(k-j)=2*2^m := by unfold m; rw [Nat.mul_comm,←Nat.pow_succ]; congr 1; omega
  have powK : (2:Nat)^k=2^j*2^(k-j) := by rw [←Nat.pow_add,show j+(k-j)=k by omega]
  have E0 : (3*u+1)/2=2^m*p := by rw [E,pow,Nat.mul_assoc]; omega
  have E1 : (3*(u+c*2^(k-j))+1)/2=2^m*(p+3*c) := by
    have H : 3*(u+c*2^(k-j))+1=2^(k-j)*(p+3*c) := by
      rw [Nat.mul_add,show 3*u+3*(c*2^(k-j))+1=(3*u+1)+3*(c*2^(k-j)) by omega,E,Nat.mul_add]
      ac_rfl
    rw [H,pow,Nat.mul_assoc]; omega
  have odd' : (u+c*2^(k-j))%2=1 := by rw [pow,show c*(2*2^m)=2*(c*2^m) by ac_rfl]; omega
  have ex : 2^j*u+c*2^k=2^j*(u+c*2^(k-j)) := by rw [powK,Nat.mul_add]; ac_rfl
  refine ⟨(scale j u).trans ((oddStep u odd).trans ?_),?_⟩
  · rw [E0]
    exact scale m p
  · rw [ex]
    refine (scale j (u+c*2^(k-j))).trans ((oddStep (u+c*2^(k-j)) odd').trans ?_)
    rw [E1]
    exact scale m (p+3*c)
theorem normalizeTwo (k j l b u v p : Nat) (Hj : j<l) (Hl : l+b<k)
    (ou : u%2=1) (ov : v%2=1)
    (E : 3*u+1=2^(l-j)*(2^b*v)) (F : 3*v+1=2^(k-l-b)*p) :
    (Converges (2^j*u) ↔ Converges p) ∧
    (Converges (2^j*u+2^k) ↔ Converges (p+9)) := by
  have A := normalize l j u (2^b*v) (2^(k-l)) Hj ou E
  have B := normalize (k-l) b v p 3 (by omega) ov (by rw [show k-l-b=k-l-b by rfl]; exact F)
  have ex : (2:Nat)^(k-l)*2^l=2^k := by rw [←Nat.pow_add,show k-l+l=k by omega]
  rw [ex,show 3*(2:Nat)^(k-l)=(3:Nat)*2^(k-l) by rfl] at A
  exact ⟨A.1.trans B.1,A.2.trans B.2⟩
theorem gapThree (t : Nat) :
    (Converges (8*t+4) ↔ Converges (3*t+2)) ∧
    (Converges (8*t+13) ↔ Converges (3*t+5)) := by
  have A := eqConv ⟨4,8⟩ ⟨2,3⟩ 3 0 (by decide +kernel) t
  have B := eqConv ⟨13,8⟩ ⟨5,3⟩ 3 0 (by decide +kernel) t
  dsimp only [Prog.at] at A B
  rw [show 8*t+4=4+8*t by omega,show 3*t+2=2+3*t by omega,
      show 8*t+13=13+8*t by omega,show 3*t+5=5+3*t by omega]
  exact ⟨A,B⟩
theorem gapThreeOdd (v : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows)
    (s : Nat) (F : 3*v+2=f.root.at s) : Converges (16*v+21) ↔ Converges (16*v+12) := by
  have A := gapThree (2*v+1)
  have B := ShadowBurdaDyadicSingleOdd.bankPort (3*v+2) f fm s F
  rw [show 2*(3*v+2)+4=3*(2*v+1)+5 by omega,show 2*(3*v+2)+1=3*(2*v+1)+2 by omega] at B
  rw [show 16*v+21=8*(2*v+1)+13 by omega,show 16*v+12=8*(2*v+1)+4 by omega]
  exact A.2.trans (B.trans A.1.symm)
theorem transfer (r : Row) (rm : r∈entries) (n j l b u v p : Nat) (Hj : j<l) (Hl : l+b<r.sep)
    (E0 : r.e.base.at n+1=2^j*u) (ou : u%2=1) (ov : v%2=1)
    (E : 3*u+1=2^(l-j)*(2^b*v)) (F : 3*v+1=2^(r.sep-l-b)*p)
    (pay : Converges (p+9) → Converges p) : Transfer (r.e.root.at n) := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨ve,ed⟩,sc⟩ := H
  have sw := (of_decide_eq_true ed).1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp r.e.root) (small (shape r.sep) r.e.base) 11 0 ve.1 n
  have R := eqConv (yp r.e.root) (large (shape r.sep) r.e.base) 11 0 ve.2 n
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (r.e.root.at n)) ↔ Converges (r.e.base.at n+(2^r.sep+1)) at L
  change Converges (Y (r.e.root.at n)) ↔ Converges (1*r.e.base.at n+1) at R
  rw [show r.e.base.at n+(2^r.sep+1)=(r.e.base.at n+1)+2^r.sep by omega,E0] at L
  rw [Nat.one_mul,E0] at R
  have N := normalizeTwo r.sep j l b u v p Hj Hl ou ov E F
  exact fun hx => R.mpr (N.1.mpr (pay (N.2.mp (L.mp hx))))
end ShadowBurdaDyadicMultiOdd
