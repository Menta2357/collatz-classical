import Even937

namespace Historical937Price

open Nexo701 TernaryBridge

set_option maxHeartbeats 80000
set_option maxRecDepth 2000

def seed (p : Nat) : Nat := 142983671982090763069466665904252 + 2^84*3^19*p
def cut (p : Nat) : Nat := 113210905883876335380222440378495 + 64*3^68*p

theorem seedLabel (p : Nat) : seed p%27=20 := by
  have equation : seed p=20+27*(5295691554892250484054320959416+832644679466356313632592243982336*p) := by
    change 142983671982090763069466665904252+22481406345591620468079990587523072*p=_
    omega
  rw [equation,Nat.add_mul_mod_self_left]

-- Exact affine book identity. The physical admission is kept in capture.
theorem cutBook (p : Nat) : 2^78*cut p=3^49*seed p+6418405556652367376788364 := by
  change 302231454903657293676544*(113210905883876335380222440378495+17800216924396384720466289678832704*p)=
    239299329230617529590083*(142983671982090763069466665904252+22481406345591620468079990587523072*p)+6418405556652367376788364
  omega

private theorem historicalBound (p : Nat) : 15*(cut p+1)<12*seed p := by
  change 15*(113210905883876335380222440378495 +
    17800216924396384720466289678832704*p+1)<
    12*(142983671982090763069466665904252 + 22481406345591620468079990587523072*p)
  omega

theorem historicalPriceBound (p r u j : Nat) (rlo : 6≤r) (rhi : r≤10)
    (hd : cut p+1=2^r*u) (hj : 3^(r-1)*u=4*j+1) :
    j<4*seed p := by
  have hh := historicalBound p
  rw [hd] at hh
  have casesR : r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 := by omega
  rcases casesR with h|h|h|h|h <;> subst r <;>
    simp only [Nat.reduceSub,Nat.reducePow] at hh hj <;> omega

theorem corridorPhase (q w W : Nat) (hq : 13≤q)
    (hl : 32*W=3^(q+3)*w+7) : W%243=23 := by
  have clock : q+3=(q-2)+5 := by omega
  rw [clock,Nat.pow_add] at hl
  let c := 3^(q-2)*w
  have hx : 3^(q-2)*3^5*w=243*c := by
    change 3^(q-2)*243*w=243*(3^(q-2)*w)
    ac_rfl
  rw [hx] at hl
  have e : W+243*(5*W)=243*(38*c+1)+23 := by omega
  have he := congrArg (fun x : Nat => x%243) e
  change (W+243*(5*W))%243=(243*(38*c+1)+23)%243 at he
  simpa [Nat.add_comm (243*(38*c+1)) 23] using he

theorem capture (p r u q w W h d : Nat) (rlo : 6≤r) (rhi : r≤10) (qlo : 13≤q)
    (hh : 0<h) (hf : W+1=2^h*d) (hod : d%2=1)
    (atW : run (85+r+2*q) (seed p)=W)
    (hd : cut p+1=2^r*u) (hj : 3^(r-1)*u=4*(4^q*w)+1)
    (hl : 32*W=3^(q+3)*w+7) :
    ∃ h M k, 0<h ∧ 0<M ∧ M<seed p ∧ M%27=20 ∧
      run k M=run ((85+r+2*q)+(h+2)) (seed p) ∧
      ((M=Even937.M1 W ∧ k=h+7) ∨ (M=Even937.M2 W ∧ k=h+3)) := by
  have phase := corridorPhase q w W qlo hl
  have bound := historicalPriceBound p r u (4^q*w) rlo rhi hd hj
  obtain ⟨M,k,hm,hprice,hlabel,hmeet,hclock⟩ :=
    Even937.historical W (seed p) h d q w (85+r+2*q) atW (by omega) hh hf hod phase qlo bound hl
  exact ⟨h,M,k,hh,hm,hprice,hlabel,hmeet,hclock⟩

end Historical937Price
