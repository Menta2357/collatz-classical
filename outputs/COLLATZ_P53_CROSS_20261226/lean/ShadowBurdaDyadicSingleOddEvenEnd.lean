import ShadowBurdaDyadicSingleOddFamilies
namespace ShadowBurdaDyadicSingleOddEvenEnd
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pair (v : Nat) :
    (Converges (8*v+2) ↔ Converges (3*v+1)) ∧
    (Converges (8*v+5) ↔ Converges (3*v+2)) := by
  have L := eqConv ⟨2,8⟩ ⟨1,3⟩ 3 0 (by decide +kernel) v
  have R := eqConv ⟨5,8⟩ ⟨2,3⟩ 3 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  rw [show 8*v+2=2+8*v by omega, show 3*v+1=1+3*v by omega,
      show 8*v+5=5+8*v by omega, show 3*v+2=2+3*v by omega]
  exact ⟨L,R⟩
theorem pairOdd (r h c : Nat) (ent : 3*r+3=2^h*c) (odd : c%2=1) (ph : (3^h*c)%4=3) :
    Converges (16*r+13) ↔ Converges (16*r+10) := by
  have H := pair (2*r+1)
  have A := ShadowBurdaAdjacentAdaptiveV3.adjacent (3*r+2) h c (by omega) odd ph
  rw [show 2*(3*r+2)=3*(2*r+1)+1 by omega,show 3*(2*r+1)+1+1=3*(2*r+1)+2 by omega] at A
  rw [show 16*r+13=8*(2*r+1)+5 by omega,show 16*r+10=8*(2*r+1)+2 by omega]
  exact H.2.trans (A.symm.trans H.1.symm)
theorem pairEven (r h b : Nat) (F : 3*r=4^h*b)
    (f : ShadowBurdaGroup1Minus1.PairRow) (fm : f∈ShadowBurdaAdjacentEvenV2.rows)
    (s : Nat) (G : 3^h*b=f.root.at s) :
    Converges (16*r+5) ↔ Converges (16*r+2) := by
  have H := pair (2*r)
  have A := ShadowBurdaAdjacentEvenV2.terminal h b f fm s G
  rw [←F,show 2+2*(3*r)=3*(2*r)+2 by omega,
      show 1+2*(3*r)=3*(2*r)+1 by omega] at A
  rw [show 16*r+5=8*(2*r)+5 by omega,show 16*r+2=8*(2*r)+2 by omega]
  exact H.2.trans (A.trans H.1.symm)
theorem transfer (r : Row) (rm : r∈entries) (n j u p : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1)
    (F : 3*u+1=2^(r.sep-j)*p) (H : Converges (p+3) → Converges p) :
    Transfer (r.e.root.at n) := by
  have H0 := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H0
  obtain ⟨⟨ve,ed⟩,sc⟩ := H0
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
  have N := ShadowBurdaDyadicSingleOdd.normalize r.sep j u p hj odd F
  exact fun hx => R.mpr (N.1.mpr (H (N.2.mp (L.mp hx))))
theorem oddEnd (r : Row) (rm : r∈entries) (n j u v h c : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1) (F : 3*u+1=2^(r.sep-j)*(16*v+10))
    (ent : 3*v+3=2^h*c) (co : c%2=1) (ph : (3^h*c)%4=3) : Transfer (r.e.root.at n) := by
  apply transfer r rm n j u (16*v+10) hj E odd F
  rw [show 16*v+10+3=16*v+13 by omega]
  exact (pairOdd v h c ent co ph).mp
theorem evenEnd (r : Row) (rm : r∈entries) (n j u v h b : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1) (F : 3*u+1=2^(r.sep-j)*(16*v+2))
    (ent : 3*v=4^h*b) (f : ShadowBurdaGroup1Minus1.PairRow) (fm : f∈ShadowBurdaAdjacentEvenV2.rows)
    (s : Nat) (G : 3^h*b=f.root.at s) : Transfer (r.e.root.at n) := by
  apply transfer r rm n j u (16*v+2) hj E odd F
  rw [show 16*v+2+3=16*v+5 by omega]
  exact (pairEven v h b ent f fm s G).mp
end ShadowBurdaDyadicSingleOddEvenEnd
