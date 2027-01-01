import ShadowBurdaAdjacentCRTV3
namespace ShadowBurdaAdjacentInverseWallV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaAdjacentAdaptiveV3
open P53Balance
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def target (h c : Nat) := (3^h*c)/12

theorem form (h c : Nat) (hh : 13≤h) (_pc : 0<c) (ph : (3^h*c)%4=1) :
    3^h*c=12*target h c+9 := by
  have E : 3^h*c%3=0 := by
    obtain ⟨k,eq⟩ : ∃ k : Nat, h=k+1 := ⟨h-1,by omega⟩
    rw [eq,Nat.pow_succ,Nat.mul_assoc,show 3*c=c*3 by ac_rfl,←Nat.mul_assoc,Nat.mul_mod]
    simp
  unfold target
  omega

private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem tail (p h c : Nat) (hh : 13≤h) (ent : p+1=2^h*c) (ph : (3^h*c)%4=1) :
    (Converges p ↔ Converges (X (target h c))) ∧
    (Converges (3*p+2) ↔ Converges (Y (target h c))) := by
  have pc : 0<c := by
    by_cases hz : c=0
    · simp [hz] at ent
    · omega
  have eq := form h c hh pc ph
  let j := target h c
  have L := (Base0Direct27.oddPrefix h c pc).1
  have R := (Base0Direct27.oddPrefix h (3*c) (by omega)).1
  rw [show 2^h*c-1=p by omega,show 3^h*c-1=12*j+8 by unfold j; omega] at L
  rw [show 2^h*(3*c)=3*(2^h*c) by ac_rfl,show 3*(2^h*c)-1=3*p+2 by omega,
      show 3^h*(3*c)=3*(3^h*c) by ac_rfl,show 3*(3^h*c)-1=36*j+26 by unfold j; omega] at R
  have Lc := converges_shift p h
  have Rc := converges_shift (3*p+2) h
  rw [L] at Lc
  rw [R] at Rc
  have l := eqConv ⟨8,12⟩ ⟨2,3⟩ 2 0 (by decide +kernel) j
  have r := eqConv ⟨26,36⟩ ⟨20,27⟩ 2 0 (by decide +kernel) j
  have l' : Converges (12*j+8) ↔ Converges (X j) := by
    simpa [Prog.at,X,Nat.add_comm] using l
  have r' : Converges (36*j+26) ↔ Converges (Y j) := by
    simpa [Prog.at,Y,Nat.add_comm] using r
  exact ⟨Lc.symm.trans l',Rc.symm.trans r'⟩

theorem orientation (e : Entry) (em : e∈entries) (t p h c : Nat) (hh : 13≤h)
    (E : e.base.at t+2=2*p+1) (ent : p+1=2^h*c) (ph : (3^h*c)%4=1) :
    Transfer (e.root.at t) ↔ (Converges (Y (target h c)) → Converges (X (target h c))) := by
  have H := List.all_eq_true.mp entryOK e em
  simp only [Bool.and_eq_true] at H
  have ve := H.1.1
  have sw := (of_decide_eq_true H.1.2).1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp e.root) (small shape e.base) 11 0 ve.1 t
  have R := eqConv (yp e.root) (large shape e.base) 11 0 ve.2 t
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (e.root.at t)) ↔ Converges (e.base.at t+2) at L
  change Converges (Y (e.root.at t)) ↔ Converges (1*e.base.at t+1) at R
  rw [E] at L
  rw [show 1*e.base.at t+1=2*p by omega] at R
  have sl := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) p
  have sr := eqConv ⟨0,2⟩ ⟨0,1⟩ 1 0 (by decide +kernel) p
  have sl' : Converges (2*p+1) ↔ Converges (3*p+2) := by simpa [Prog.at,Nat.add_comm] using sl
  have sr' : Converges (2*p) ↔ Converges p := by simpa [Prog.at] using sr
  obtain ⟨x,y⟩ := tail p h c hh ent ph
  have LL := L.trans (sl'.trans y)
  have RR := R.trans (sr'.trans x)
  exact ⟨fun T hy => RR.mp (T (LL.mpr hy)),fun T hx => RR.mpr (T (LL.mp hx))⟩

theorem weightBound : entries.all (fun e => decide (AutoRank.high weights522 e.root.a e.root.d=1))=true := by
  decide +kernel
theorem coeff : entries.all (fun e => decide (12*e.root.a+9 < 64*(e.base.a+3) ∧ 12*e.root.d ≤ 64*e.base.d))=true := by
  decide +kernel

theorem big (h : Nat) (hh : 13≤h) : 128*2^h≤3^h := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, h=13+k := ⟨h-13,by omega⟩
  rw [Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) k)) ?_
  exact Nat.mul_le_mul_right _ (by decide)

theorem wall (e : Entry) (em : e∈entries) (t p h c : Nat) (hh : 13≤h)
    (E : e.base.at t+2=2*p+1) (ent : p+1=2^h*c) (ph : (3^h*c)%4=1) :
    e.root.at t < target h c ∧ ¬NewDown (e.root.at t) (target h c) := by
  have pc : 0<c := by by_cases hz : c=0 <;> simp_all <;> omega
  have D := form h c hh pc ph
  have H := Nat.mul_le_mul_right c (big h hh)
  rw [Nat.mul_assoc,←ent,D] at H
  have C := of_decide_eq_true (List.all_eq_true.mp coeff e em)
  have S := Nat.mul_le_mul_right t C.2
  simp only [Prog.at] at E ⊢
  have I : 12*(e.root.a+e.root.d*t)+9 < 64*(e.base.a+e.base.d*t+3) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    omega
  have lt : e.root.a+e.root.d*t < target h c := by omega
  refine ⟨lt,?_⟩
  have B := of_decide_eq_true (List.all_eq_true.mp weightBound e em)
  have ub := AutoRank.upper weights522 e.root.a e.root.d t
  rw [B] at ub
  have lb := AutoRank.baseBound (fun g => decide (target h c%g.m=g.r)) weights522
  change 1≤AutoRank.wt weights522 (target h c) at lb
  have U := Nat.mul_le_mul_right (2*(e.root.a+e.root.d*t)+1) ub
  have V := Nat.mul_le_mul_right (2*target h c+1) lb
  unfold NewDown newRank AutoRank.rank
  omega
end ShadowBurdaAdjacentInverseWallV2
