import Std
namespace GapSelector
def F (n : Nat) : Nat := if n%2=0 then n/2 else (3*n+1)/2
def run : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => run k (F n)

theorem run_add (i j n : Nat) : run (i+j) n = run j (run i n) := by
  induction i generalizing n with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add]; exact ih (F n)

private theorem fe (z : Nat) : F (2*z)=z := by
  unfold F
  have h : 2*z%2=0 := by omega
  rw [if_pos h]
  omega
private theorem fo (z : Nat) : F (2*z+1)=3*z+2 := by
  unfold F
  have h : (2*z+1)%2≠0 := by omega
  rw [if_neg h]
  omega
private theorem p1_0 (z : Nat) : run 1 (0+2*z) = 0+1*z := by
  simp only [run]
  rw [show 0+2*z=2*(0+1*z) by omega, fe]
  all_goals omega
private theorem p2_2 (z : Nat) : run 2 (2+4*z) = 2+3*z := by
  simp only [run]
  rw [show 2+4*z=2*(1+2*z) by omega, fe]
  rw [show 1+2*z=2*(0+1*z)+1 by omega, fo]
  all_goals omega
private theorem p2_1 (z : Nat) : run 2 (1+4*z) = 1+3*z := by
  simp only [run]
  rw [show 1+4*z=2*(0+2*z)+1 by omega, fo]
  rw [show 3*(0+2*z)+2=2*(1+3*z) by omega, fe]
  all_goals omega
private theorem p3_4 (z : Nat) : run 3 (4+8*z) = 2+3*z := by
  simp only [run]
  rw [show 4+8*z=2*(2+4*z) by omega, fe]
  rw [show 2+4*z=2*(1+2*z) by omega, fe]
  rw [show 1+2*z=2*(0+1*z)+1 by omega, fo]
  all_goals omega
private theorem p3_5 (z : Nat) : run 3 (5+8*z) = 2+3*z := by
  simp only [run]
  rw [show 5+8*z=2*(2+4*z)+1 by omega, fo]
  rw [show 3*(2+4*z)+2=2*(4+6*z) by omega, fe]
  rw [show 4+6*z=2*(2+3*z) by omega, fe]
  all_goals omega
private theorem p4_12 (z : Nat) : run 4 (12+16*z) = 8+9*z := by
  simp only [run]
  rw [show 12+16*z=2*(6+8*z) by omega, fe]
  rw [show 6+8*z=2*(3+4*z) by omega, fe]
  rw [show 3+4*z=2*(1+2*z)+1 by omega, fo]
  rw [show 3*(1+2*z)+2=2*(2+3*z)+1 by omega, fo]
  all_goals omega
private theorem p4_1 (z : Nat) : run 4 (1+16*z) = 1+9*z := by
  simp only [run]
  rw [show 1+16*z=2*(0+8*z)+1 by omega, fo]
  rw [show 3*(0+8*z)+2=2*(1+12*z) by omega, fe]
  rw [show 1+12*z=2*(0+6*z)+1 by omega, fo]
  rw [show 3*(0+6*z)+2=2*(1+9*z) by omega, fe]
  all_goals omega
private theorem p4_6 (z : Nat) : run 4 (6+16*z) = 4+9*z := by
  simp only [run]
  rw [show 6+16*z=2*(3+8*z) by omega, fe]
  rw [show 3+8*z=2*(1+4*z)+1 by omega, fo]
  rw [show 3*(1+4*z)+2=2*(2+6*z)+1 by omega, fo]
  rw [show 3*(2+6*z)+2=2*(4+9*z) by omega, fe]
  all_goals omega
private theorem p4_3 (z : Nat) : run 4 (3+16*z) = 2+9*z := by
  simp only [run]
  rw [show 3+16*z=2*(1+8*z)+1 by omega, fo]
  rw [show 3*(1+8*z)+2=2*(2+12*z)+1 by omega, fo]
  rw [show 3*(2+12*z)+2=2*(4+18*z) by omega, fe]
  rw [show 4+18*z=2*(2+9*z) by omega, fe]
  all_goals omega

theorem gate (g : Nat) (hg : 0<g) :
    ∃ k r c b g' : Nat, k≤4 ∧ r<2^k ∧ c%2=1 ∧ g'<g ∧
      4*g'≤3*g ∧ ∀ z, run k (r+2^k*z)=b+c*z ∧
                         run k (r+2^k*z+g)=b+c*z+g' := by
  by_cases e : g%2=0
  · refine ⟨1,0,1,0,g/2,by decide,by decide,by decide,by omega,by omega,?_⟩
    intro z
    constructor
    · simpa using p1_0 z
    · change run 1 (0+2*z+g)=0+1*z+g/2
      rw [show 0+2*z+g=0+2*(z+g/2) by omega,p1_0]
      omega
  by_cases c3 : g%4=3
  · refine ⟨2,2,3,2,3*(g/4)+2,by decide,by decide,by decide,by omega,by omega,?_⟩
    intro z
    constructor
    · exact p2_2 z
    · change run 2 (2+4*z+g)=2+3*z+(3*(g/4)+2)
      rw [show 2+4*z+g=1+4*(z+g/4+1) by omega,p2_1]
      omega
  by_cases c1 : g%8=1
  · refine ⟨3,4,3,2,3*(g/8),by decide,by decide,by decide,by omega,by omega,?_⟩
    intro z
    constructor
    · exact p3_4 z
    · change run 3 (4+8*z+g)=2+3*z+3*(g/8)
      rw [show 4+8*z+g=5+8*(z+g/8) by omega,p3_5]
      omega
  by_cases c5 : g%16=5
  · refine ⟨4,12,9,8,9*(g/16)+2,by decide,by decide,by decide,by omega,by omega,?_⟩
    intro z
    constructor
    · exact p4_12 z
    · change run 4 (12+16*z+g)=8+9*z+(9*(g/16)+2)
      rw [show 12+16*z+g=1+16*(z+g/16+1) by omega,p4_1]
      omega
  have c13 : g%16=13 := by omega
  refine ⟨4,6,9,4,9*(g/16)+7,by decide,by decide,by decide,by omega,by omega,?_⟩
  intro z
  constructor
  · exact p4_6 z
  · change run 4 (6+16*z+g)=4+9*z+(9*(g/16)+7)
    rw [show 6+16*z+g=3+16*(z+g/16+1) by omega,p4_3]
    omega

private theorem tab :
  (List.range 16).all (fun b => (List.range 16).all (fun d =>
    if d%2=1 then (List.range 16).all (fun r =>
      (List.range 16).any (fun u => decide ((b+d*u)%16=r))) else true)) = true := by
  decide +kernel

private theorem pick (b d r k : Nat) (odd : d%2=1) (hk:k≤4) (hr:r<2^k) :
    ∃ u, (b+d*u)%2^k=r := by
  have h16 : r<16 := by
    have le : 2^k≤2^4 := Nat.pow_le_pow_right (by decide) hk
    omega
  have h1 := List.all_eq_true.mp tab (b%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h2 := List.all_eq_true.mp h1 (d%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have mod2 : d%16%2=1 := by omega
  rw [if_pos mod2] at h2
  have h3 := List.all_eq_true.mp h2 r (List.mem_range.mpr h16)
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp h3
  have q : (b%16+d%16*u)%16=r := of_decide_eq_true hu
  have eq : (b+d*u)%16=r := by
    rw [Nat.add_mod b (d*u), Nat.mul_mod d u 16]
    rw [Nat.add_mod (b%16) (d%16*u), Nat.mul_mod (d%16) u 16, Nat.mod_mod, Nat.mod_mod] at q
    exact q
  refine ⟨u,?_⟩
  have dm : 2^k ∣ 16 := Nat.pow_dvd_pow 2 hk
  rw [← Nat.mod_mod_of_dvd _ dm,eq,Nat.mod_eq_of_lt hr]

theorem selector (g : Nat) :
    ∀ b d, d%2=1 →
    ∃ t h, ∀ z, run h (b+d*(t+2^h*z))=run h (b+d*(t+2^h*z)+g) := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro b d odd
    by_cases hz : g=0
    · subst g
      exact ⟨0,0,fun _ => by simp⟩
    obtain ⟨k,r,c,v,g',hk,hr,hc,down,_,paths⟩ := gate g (by omega)
    obtain ⟨u,hu⟩ := pick b d r k odd hk hr
    let q := (b+d*u)/2^k
    have qeq : b+d*u=r+2^k*q := by
      unfold q
      rw [← hu,Nat.mod_add_div]
    have od : (c*d)%2=1 := by rw [Nat.mul_mod,hc,odd]
    obtain ⟨w,j,H⟩ := ih g' down (v+c*q) (c*d) od
    refine ⟨u+2^k*w,k+j,?_⟩
    intro z
    let y := w+2^j*z
    have hpos : b+d*(u+2^k*w+2^(k+j)*z)=r+2^k*(q+d*y) := by
      rw [Nat.pow_add]
      have hA : u+2^k*w+(2^k*2^j)*z=u+2^k*y := by
        unfold y
        simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      rw [hA,Nat.mul_add,← Nat.add_assoc,qeq,Nat.mul_add]
      simp only [y, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      ac_rfl
    rw [hpos,run_add,run_add,(paths (q+d*y)).1,(paths (q+d*y)).2]
    have hv : v+c*(q+d*y)=v+c*q+(c*d)*y := by
      rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [hv]
    exact H z

theorem everyGap (g : Nat) :
    ∃ r h, ∀ z, run h (r+2^h*z)=run h (r+2^h*z+g) := by
  simpa using selector g 0 1 (by decide)

#print axioms gate
#print axioms selector
#print axioms everyGap
end GapSelector
