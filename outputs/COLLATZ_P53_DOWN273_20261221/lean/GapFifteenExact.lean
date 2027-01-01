import GapFifteenControl
namespace GapFifteenExact
open GapSelector
set_option maxHeartbeats 150000000

private theorem lin (D n u : Nat) : D*(n*u+1)=n*(D*u)+D := by
  simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
private theorem lin2 (D n u v : Nat) : D*(n*u+v)=n*(D*u)+D*v := by
  simp only [Nat.mul_add]; ac_rfl
private theorem odd (u : Nat) : F (2*u+1)=3*u+2 := by
  unfold F; rw [if_neg (by omega)]; omega

private theorem y0 (D u : Nat) (hd : 9≤D) (he : D%2=1) (hu : 0<u) :
    run 1 (D*(2*u+1)-10)=D*(3*u+2)-(D+29)/2 := by
  change F (D*(2*u+1)-10)=_
  rw [lin,lin2]
  have z : 1≤D*u := Nat.mul_pos (by omega) hu
  unfold F
  rw [if_neg (by omega)]
  omega

private theorem y1 (E u : Nat) (he : E%2=1) (hd : 3≤E) (hu : 0<u) :
    run 2 ((3*E)*(2*(2*u+1))-10)=E*(3*u+2)-(E+5)/2 := by
  have a : (3*E)*(2*(2*u+1))=12*(E*u)+6*E := by
    rw [← Nat.mul_assoc,show (3:Nat)*E*2=6*E by ac_rfl,lin]
    rw [Nat.mul_assoc 6 E u]; omega
  rw [a,lin2]
  change F (F (12*(E*u)+6*E-10))=_
  have h0 : F (12*(E*u)+6*E-10)=6*(E*u)+3*E-5 := by
    unfold F; rw [if_pos (by omega)]; omega
  have h1 : F (6*(E*u)+3*E-5)=(6*(E*u)+3*E-5)/2 := by
    unfold F; rw [if_pos (by omega)]
  rw [h0,h1]
  have z : 0<E*u := Nat.mul_pos (by omega) hu
  omega

private theorem y2 (D u : Nat) (hd : 9≤D) (he : D%2=1) (hu : 0<u) :
    run 3 (D*(4*(2*u+1))-10)=D*(3*u+2)-(D+7)/2 := by
  have a : D*(4*(2*u+1))=8*(D*u)+4*D := by rw [← Nat.mul_assoc, Nat.mul_comm D 4,Nat.mul_assoc,lin,Nat.mul_add,← Nat.mul_assoc]
  rw [a,lin2]
  change F (F (F (8*(D*u)+4*D-10)))=_
  have h0 : F (8*(D*u)+4*D-10)=4*(D*u)+2*D-5 := by
    unfold F; rw [if_pos (by omega)]; omega
  have h1 : F (4*(D*u)+2*D-5)=6*(D*u)+3*D-7 := by
    unfold F; rw [if_neg (by omega)]; omega
  have h2 : F (6*(D*u)+3*D-7)=(6*(D*u)+3*D-7)/2 := by
    unfold F; rw [if_pos (by omega)]
  rw [h0,h1,h2]
  have z : 0<D*u := Nat.mul_pos (by omega) hu
  omega

theorem normalize (h : Nat) : ∃ K C, 0<C ∧ ∀ u, 0<u →
    run (h+1) (9*(2^h*(2*u+1))-10)=3^K*(3*u+2)-C := by
  let k := h/3
  let r := h%3
  have split : h=3*k+r := by unfold k r; omega
  have powE : 2^h=8^k*2^r := by rw [split,Nat.pow_add,Nat.pow_mul]
  have D : 9^k*9=3^(2*k+2) := by rw [Nat.pow_add,Nat.pow_mul]
  have dp : 9≤3^(2*k+2) := by
    rw [← D,Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have ep : 3≤3^(2*k+1) := by
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have factor : 3^(2*k+2)=3*3^(2*k+1) := by rw [show 2*k+2=(2*k+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have lift (u : Nat) (hu : 0<u) :
      run (h+1) (9*(2^h*(2*u+1))-10)
        = run (r+1) (3^(2*k+2)*(2^r*(2*u+1))-10) := by
    rw [show h+1=3*k+(r+1) by omega,powE,run_add,Nat.mul_assoc (8^k), GapFifteenCycle.right k 9 _ (by decide)]
    · rw [← Nat.mul_assoc,D,Nat.mul_assoc]
    · exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have cases : r=0 ∨ r=1 ∨ r=2 := by unfold r; omega
  rcases cases with h0 | h1 | h2
  · refine ⟨2*k+2,(3^(2*k+2)+29)/2,by omega,?_⟩
    intro u hu
    rw [lift u hu,h0]
    simp only [Nat.pow_zero,Nat.one_mul]
    exact y0 _ u dp (RationalEntry.powOdd _) hu
  · refine ⟨2*k+1,(3^(2*k+1)+5)/2,by omega,?_⟩
    intro u hu
    rw [lift u hu,h1,factor]
    exact y1 _ u (RationalEntry.powOdd _) ep hu
  · refine ⟨2*k+2,(3^(2*k+2)+7)/2,by omega,?_⟩
    intro u hu
    rw [lift u hu,h2]
    exact y2 _ u dp (RationalEntry.powOdd _) hu

theorem selectExact (h b d : Nat) (hd : d%2=1) :
    ∃ t H, ∀ z, let q := b+d*(t+2^H*z)
      (121+729*q)%2^(h+1)=2^h ∧
        run H (1079+6561*q)=run H (121+729*q) := by
  let e := 729*d
  have he : e%2=1 := by unfold e; rw [Nat.mul_mod,hd]
  obtain ⟨t0,v,hv⟩ := NormalizedBridge.pickExact (h+1) (121+729*b) e (2^h) he
  obtain ⟨K,C,cp,norm⟩ := normalize h
  have od : (3*e)%2=1 := by rw [Nat.mul_mod,he]
  obtain ⟨t1,k,meet⟩ := AnyOffset.minusOffset K C (3*(v+e)+2) (3*e) cp od
  refine ⟨t0+2^(h+1)*(1+t1),h+1+k,?_⟩
  intro z
  dsimp only
  let y := t1+2^k*z
  let q := b+d*(t0+2^(h+1)*(1+t1)+2^(h+1+k)*z)
  let u := v+e+e*y
  let x := 121+729*q
  have hu : 0<u := by
    unfold u
    have ep : 0<e := by omega
    omega
  have eq : x=2^h*(2*u+1) := by
    have eh : 2^(h+1+k)=2^(h+1)*2^k := Nat.pow_add _ _ _
    unfold x q
    rw [eh]
    calc
      121+729*(b+d*(t0+2^(h+1)*(1+t1)+2^(h+1)*2^k*z)) =
          ((121+729*b)+e*t0)+2^(h+1)*(e*(1+y)) := by
            unfold y e
            simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
            ac_rfl
      _ = 2^h*(2*u+1) := by
        rw [hv]
        unfold u
        simp only [Nat.pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
        ac_rfl
  have ey : 1079+6561*q=9*x-10 := by unfold x; omega
  change x%2^(h+1)=2^h ∧ run (h+1+k) (1079+6561*q)=run (h+1+k) x
  have hVal : (2^h*(2*u+1))%2^(h+1)=2^h := by
    rw [Nat.pow_succ,Nat.mul_mod_mul_left,show (2*u+1)%2=1 by omega,Nat.mul_one]
  refine ⟨by simpa only [eq] using hVal,?_⟩
  rw [ey,eq,run_add (h+1) k,run_add (h+1) k,norm u hu]
  rw [run_add h 1,NormalizedBridge.run_even]
  change run k (3^K*(3*u+2)-C)=run k (F (2*u+1))
  rw [odd]
  have F0 : 3*u+2=3*(v+e)+2+3*e*(t1+2^k*z) := by
    unfold u y
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    ac_rfl
  rw [F0]
  exact meet z

#print axioms selectExact
#print axioms normalize
end GapFifteenExact
