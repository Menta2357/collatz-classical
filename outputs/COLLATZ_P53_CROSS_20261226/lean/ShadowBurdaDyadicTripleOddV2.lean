import ShadowBurdaDyadicMultiOddNegativeFamilies
namespace ShadowBurdaDyadicTripleOddV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicMultiOdd (normalize)
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem normalizeTwoCoeff (k j l b u v p c : Nat) (Hj : j<l) (Hl : l+b<k)
    (ou : u%2=1) (ov : v%2=1)
    (E : 3*u+1=2^(l-j)*(2^b*v)) (F : 3*v+1=2^(k-l-b)*p) :
    (Converges (2^j*u) ↔ Converges p) ∧
    (Converges (2^j*u+c*2^k) ↔ Converges (p+9*c)) := by
  have A := normalize l j u (2^b*v) (c*2^(k-l)) Hj ou E
  have B := normalize (k-l) b v p (3*c) (by omega) ov F
  have ex : (2:Nat)^(k-l)*2^l=2^k := by rw [←Nat.pow_add,show k-l+l=k by omega]
  rw [Nat.mul_assoc c (2^(k-l)) (2^l),ex,←Nat.mul_assoc 3 c (2^(k-l))] at A
  rw [show 3*(3*c)=9*c by omega] at B
  exact ⟨A.1.trans B.1,A.2.trans B.2⟩
theorem normalizeThree (k j b d u v w p : Nat) (hl : j+1+b+1+d<k)
    (ou : u%2=1) (ov : v%2=1) (ow : w%2=1)
    (E : 3*u+1=2^(1+b)*v) (F : 3*v+1=2^(1+d)*w)
    (G : 3*w+1=2^(k-j-2-b-d)*p) :
    (Converges (2^j*u) ↔ Converges p) ∧
    (Converges (2^j*u+2^k) ↔ Converges (p+27)) := by
  let m:=j+1+b+1+d
  have A := normalizeTwoCoeff m j (j+1) b u v w (2^(k-m)) (by omega) (by unfold m; omega) ou ov
    (by rw [show j+1-j=1 by omega,E,Nat.pow_add,Nat.mul_assoc])
    (by
      have ex : m-(j+1)-b=1+d := by unfold m; omega
      rw [ex]
      exact F)
  have ex : (2:Nat)^(k-m)*2^m=2^k := by rw [←Nat.pow_add,show k-m+m=k by unfold m; omega]
  rw [ex] at A
  have B := normalize (k-m) 0 w p 9 (by unfold m; omega) ow
    (by rw [Nat.sub_zero,show k-m=k-j-2-b-d by unfold m; omega]; exact G)
  simp only [Nat.pow_zero,Nat.one_mul] at B
  exact ⟨A.1.trans B.1,A.2.trans B.2⟩
theorem pair (s h c : Nat) (ent : 9*s+6=2^h*c) (odd : c%2=1) (ph : (3^h*c)%4=3) :
    Converges (512*s+309) ↔ Converges (512*s+282) := by
  have L := eqConv ⟨309,512⟩ ⟨11,18⟩ 8 0 (by decide +kernel) s
  have R := eqConv ⟨282,512⟩ ⟨10,18⟩ 8 0 (by decide +kernel) s
  dsimp only [Prog.at] at L R
  have A := ShadowBurdaAdjacentAdaptiveV3.adjacent (9*s+5) h c (by omega) odd ph
  rw [show 2*(9*s+5)=10+18*s by omega,show 10+18*s+1=11+18*s by omega] at A
  rw [show 512*s+309=309+512*s by omega,show 512*s+282=282+512*s by omega]
  exact L.trans (A.symm.trans R.symm)
theorem transfer (r : Row) (rm : r∈entries) (n j b d u v w p : Nat) (hl : j+1+b+1+d<r.sep)
    (E0 : r.e.base.at n+1=2^j*u) (ou : u%2=1) (ov : v%2=1) (ow : w%2=1)
    (E : 3*u+1=2^(1+b)*v) (F : 3*v+1=2^(1+d)*w) (G : 3*w+1=2^(r.sep-j-2-b-d)*p)
    (pay : Converges (p+27) → Converges p) : Transfer (r.e.root.at n) := by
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
  have N := normalizeThree r.sep j b d u v w p hl ou ov ow E F G
  exact fun hx => R.mpr (N.1.mpr (pay (N.2.mp (L.mp hx))))
end ShadowBurdaDyadicTripleOddV2
