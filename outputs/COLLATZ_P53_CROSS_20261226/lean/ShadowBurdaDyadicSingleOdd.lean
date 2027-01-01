import ShadowBurdaDyadicOddOneFamilies
namespace ShadowBurdaDyadicSingleOdd
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem oddStep (u : Nat) (odd : u%2=1) : Converges u ↔ Converges ((3*u+1)/2) := by
  let t:=u/2
  have E : u=1+2*t := by unfold t; omega
  have H := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) t
  dsimp only [Prog.at] at H
  rw [E,show (3*(1+2*t)+1)/2=2+3*t by omega]
  exact H
theorem normalize (k j u p : Nat) (hj : j<k) (odd : u%2=1)
    (E : 3*u+1=2^(k-j)*p) :
    (Converges (2^j*u) ↔ Converges p) ∧
    (Converges (2^j*u+2^k) ↔ Converges (p+3)) := by
  let m:=k-j-1
  have pow : (2:Nat)^(k-j)=2*2^m := by unfold m; rw [Nat.mul_comm,←Nat.pow_succ]; congr 1; omega
  have powK : (2:Nat)^k=2^j*2^(k-j) := by rw [←Nat.pow_add,show j+(k-j)=k by omega]
  have E0 : (3*u+1)/2=2^m*p := by rw [E,pow,Nat.mul_assoc]; omega
  have E1 : (3*(u+2^(k-j))+1)/2=2^m*(p+3) := by
    have H : 3*(u+2^(k-j))+1=2^(k-j)*(p+3) := by
      rw [Nat.mul_add,show 3*u+3*2^(k-j)+1=(3*u+1)+3*2^(k-j) by omega,E,Nat.mul_add]; ac_rfl
    rw [H,pow,Nat.mul_assoc]; omega
  have odd' : (u+2^(k-j))%2=1 := by rw [pow]; omega
  refine ⟨(scale j u).trans ((oddStep u odd).trans ?_),?_⟩
  · rw [E0]
    exact scale m p
  · rw [powK,←Nat.mul_add]
    refine (scale j (u+2^(k-j))).trans ((oddStep (u+2^(k-j)) odd').trans ?_)
    rw [E1]
    exact scale m (p+3)
theorem bankPort (t : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows)
    (s : Nat) (F : t=f.root.at s) : Converges (2*t+4) ↔ Converges (2*t+1) := by
  have L := eqConv ⟨4,2⟩ ⟨2,1⟩ 1 0 (by decide +kernel) t
  have R := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) t
  dsimp only [Prog.at] at L R
  rw [Nat.one_mul] at L
  have H := pairEq ShadowBurdaDyadicOddPort.bank.shape f (ShadowBurdaDyadicOddPort.pairValid f fm) s
  change Converges (f.root.at s+2) ↔ Converges (3*f.root.at s+2) at H
  rw [←F,show t+2=2+t by omega,show 3*t+2=2+3*t by omega] at H
  rw [show 2*t+4=4+2*t by omega,show 2*t+1=1+2*t by omega]
  exact L.trans (H.trans R.symm)
theorem transfer (r : Row) (rm : r∈entries) (n j u t : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1)
    (F : 3*u+1=2^(r.sep-j)*(2*t+1))
    (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows) (s : Nat) (G : t=f.root.at s) :
    Transfer (r.e.root.at n) := by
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
  rw [show r.e.base.at n+(2^r.sep+1)=(r.e.base.at n+1)+2^r.sep by omega,E] at L
  rw [Nat.one_mul,E] at R
  have N := normalize r.sep j u (2*t+1) hj odd F
  have port := bankPort t f fm s G
  intro hx
  apply R.mpr
  apply N.1.mpr
  apply port.mp
  rw [show 2*t+4=(2*t+1)+3 by omega]
  exact N.2.mp (L.mp hx)
end ShadowBurdaDyadicSingleOdd
