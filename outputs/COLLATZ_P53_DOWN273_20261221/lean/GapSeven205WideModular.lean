import GapSeven205WideComplete85
namespace GapSeven205WideModular
set_option maxHeartbeats 150000000

private theorem lin (c d x M : Nat) :
    (c+d*x)%M = (c%M+(d%M*x)%M)%M := by
  rw [Nat.add_mod]
  have e : (d*x)%M = (d%M*x)%M := by rw [Nat.mul_mod d x M,Nat.mul_mod (d%M) x M,Nat.mod_mod]
  rw [e]

private theorem scale (I b d x : Nat) (inv : (I*d)%17179869184=64) :
    (I*(b+d*x))%17179869184 =
    ((I*b)%17179869184+64*(x%268435456))%17179869184 := by
  rw [Nat.mul_add,← Nat.mul_assoc,lin,inv]
  rw [show 17179869184=64*268435456 by decide, Nat.mul_mod_mul_left]

private theorem same (b d u : Nat) (h : b=11239179347+17179869184*u) :
    (d*b)%17179869184 = (d*11239179347)%17179869184 := by
  rw [h,Nat.mul_add,← Nat.mul_assoc,lin]
  have z : (d*17179869184)%17179869184=0 := by rw [Nat.mul_comm,Nat.mul_mod_right]
  rw [z,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

theorem cut_iff (b w r u I t : Nat) (hr : r<268435456)
    (link : b+(64*w)*r=11239179347+17179869184*u)
    (inv : (I*(64*w))%17179869184=64)
    (hu : u%3=2) (hw : w%27=0) :
    Phase1107GuardedCandidate.Cut (b+(64*w)*t) ↔ t%268435456=r := by
  constructor
  · rintro ⟨v,hv,_⟩
    unfold Phase1107GuardedCandidate.a at hv
    have e := (same _ I _ hv).trans (same _ I _ link).symm
    rw [scale I b (64*w) t inv,scale I b (64*w) r inv,Nat.mod_eq_of_lt hr] at e
    have hq : (I*b)%17179869184<17179869184 := Nat.mod_lt _ (by decide)
    have ht : t%268435456<268435456 := Nat.mod_lt _ (by decide)
    generalize hm : (I*b)%17179869184 = p at e hq
    generalize hn : t%268435456 = q at e ht ⊢
    clear link inv hv hm hn
    by_cases hq1 : p+64*q < 17179869184
    · rw [Nat.mod_eq_of_lt hq1] at e
      by_cases hr1 : p+64*r < 17179869184
      · rw [Nat.mod_eq_of_lt hr1] at e; omega
      · have ge : 17179869184≤p+64*r := by omega
        rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (by omega)] at e; omega
    · have ge : 17179869184≤p+64*q := by omega
      rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (by omega)] at e
      by_cases hr1 : p+64*r < 17179869184
      · rw [Nat.mod_eq_of_lt hr1] at e; omega
      · have ge' : 17179869184≤p+64*r := by omega
        rw [Nat.mod_eq_sub_mod ge',Nat.mod_eq_of_lt (by omega)] at e; omega
  · intro ht
    let z := t/268435456
    have he : t=r+268435456*z := by unfold z; omega
    refine ⟨u+w*z,?_,?_⟩
    · unfold Phase1107GuardedCandidate.a
      rw [he,Nat.mul_add,← Nat.add_assoc,link,Nat.mul_add]
      rw [Nat.mul_assoc]
      rw [show 268435456*z=268435456*z by rfl]
      rw [← Nat.mul_assoc,Nat.mul_comm 64 w,Nat.mul_assoc]
      rw [← Nat.mul_assoc 64 268435456 z,show 64*268435456=17179869184 by decide, ← Nat.mul_assoc w 17179869184 z,Nat.mul_comm w 17179869184,Nat.mul_assoc,Nat.add_assoc]
    · have h3 : w%3=0 := by omega
      unfold Phase1107GuardedCandidate.Guard
      rw [Nat.add_mod u (w*z) 3, Nat.mul_mod w z 3, h3, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod, hu]
      refine ⟨by decide,?_⟩
      rw [Nat.add_mod u (w*z) 27,Nat.mul_mod w z 27,hw,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
      omega
#print axioms cut_iff
end GapSeven205WideModular
