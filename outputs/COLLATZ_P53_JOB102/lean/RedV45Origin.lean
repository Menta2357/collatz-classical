import RedV45Height
namespace RedV45
set_option maxHeartbeats 1500000
theorem originProgressions (k m B D : Nat) (hD:D%2=1) :
    ∃ w₀ wd n : Nat, 0<wd ∧ ∀ t : Nat, ∃ u : Nat, 0<u ∧
      B+D*(w₀+wd*t)=2^k*u ∧ (3^(k+6)*u)%4=1 ∧
      TerrasClock.orbit (27*2^(k+1)*u+1) n =
      TerrasClock.orbit (243*2^(k+1)*u-1) n := by
  let p:=3^(k+6)%4
  have hp:p=1 ∨ p=3 := by
    have Q:3^(k+6)%2=1 := powOdd _
    have E:(3^(k+6)%4)%2=3^(k+6)%2 := Nat.mod_mod_of_dvd _ (by decide)
    dsimp [p];omega
  have ppos:0<p := by omega
  have P:2^(k+2)=2^k*4 := by rw [Nat.pow_add]
  have H:2^k*p<2^(k+2) := by
    rw [P]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  obtain ⟨r,q,hr,E⟩:=solve (k+2) B D (2^k*p) hD H
  let z:=p+4*q
  have hz:0<z := by dsimp [z];omega
  obtain ⟨n,s,hs,J⟩:=everyHeight (k+1) m z D hz hD
  let Q:=2^(k+2)
  let W:=2^(n+m+6)
  refine ⟨r+Q*s,Q*W,k+1+2+(n+m+6),Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),?_⟩
  intro t
  let u:=z+4*(D*(s+W*t))
  have hu:0<u := by dsimp [u];omega
  refine ⟨u,hu,?_,?_,J t⟩
  · have L:B+D*(r+Q*s+Q*W*t)=B+D*r+Q*(D*(s+W*t)) := by
      simp only [Nat.mul_add];ac_rfl
    rw [L,E]
    change 2^k*p+2^(k+2)*q+2^(k+2)*(D*(s+W*t))=2^k*u
    rw [P]
    dsimp [u,z]
    simp only [Nat.mul_add]
    ac_rfl
  · have U:u%4=p := by dsimp [u,z];omega
    rw [Nat.mul_mod,U]
    change (p*p)%4=1
    rcases hp with h|h <;> simp [h]
#print axioms originProgressions
end RedV45
