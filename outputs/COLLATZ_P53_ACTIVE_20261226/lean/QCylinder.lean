import QAutomaton
namespace QAutomaton
open TerrasClock (orbit)
open RecursiveK16 (Q)
set_option maxHeartbeats 600000

-- Fixing one bit preserves odd slopes, whichever arm is taken first.
private theorem line (x d i : Nat) (hd : d%2=1) :
    ∃ a c : Nat, c%2=1 ∧ ∀ t, F (x+d*(i+2*t))=a+c*t := by
  let z := x+d*i
  have eq (t : Nat) : x+d*(i+2*t)=z+2*(d*t) := by
    unfold z
    rw [Nat.mul_add,Nat.add_assoc,show d*(2*t)=2*(d*t) by ac_rfl]
  by_cases odd : z%2=1
  · refine ⟨(3*z+1)/2,3*d,by omega,?_⟩
    intro t
    rw [eq]
    simp only [F,TerrasClock.orbit,TerrasClock.shortcut]
    rw [if_pos (by omega),Nat.mul_assoc 3 d]
    omega
  · refine ⟨z/2,d,hd,?_⟩
    intro t
    rw [eq]
    simp only [F,TerrasClock.orbit,TerrasClock.shortcut]
    rw [if_neg (by omega)]
    omega

private theorem bitClass (x d : Nat) (b : Bool) (hd : d%2=1) :
    ∃ i : Nat, i<2 ∧ ∀ t, (x+d*t)%2=b.toNat ↔ t%2=i := by
  refine ⟨(x+b.toNat)%2,by omega,?_⟩
  intro t
  have : b.toNat ≤ 1 := by cases b <;> decide
  rw [Nat.add_mod x (d*t), Nat.mul_mod, hd, Nat.one_mul,Nat.mod_mod]
  omega

theorem cylinder (bs : List Bool) (a : State) (x d y e : Nat) (hd : d%2=1) (he : e%2=1) :
    ∃ r : Nat, r<2^bs.length ∧ ∀ t,
      Tracks a (x+d*t) (y+e*t) bs ↔ ∃ k : Nat, t=r+2^bs.length*k := by
  induction bs generalizing a x d y e with
  | nil =>
    refine ⟨0,by decide,?_⟩
    intro t
    exact ⟨fun _ => ⟨t,by simp⟩,fun _ => True.intro⟩
  | cons b bs ih =>
    obtain ⟨i,hi,bit⟩ := bitClass x d b hd
    obtain ⟨X,D,hD,l⟩ := line x d i hd
    obtain ⟨Y,E,hE,r⟩ := line y e i he
    have tail : ∃ v : Nat, v<2^bs.length ∧ ∀ t,
        Tracks a (x+d*(i+2*t)) (y+e*(i+2*t)) (b::bs) ↔
        ∃ k : Nat, t=v+2^bs.length*k := by
      by_cases sw : swap a b
      · obtain ⟨v,hv,p⟩ := ih (step a b) Y E X D hE hD
        refine ⟨v,hv,?_⟩
        intro t
        rw [Tracks,bit,if_pos sw,l,r,and_iff_right (by omega)]
        exact p t
      · obtain ⟨v,hv,p⟩ := ih (step a b) X D Y E hD hE
        refine ⟨v,hv,?_⟩
        intro t
        rw [Tracks,bit,if_neg sw,l,r,and_iff_right (by omega)]
        exact p t
    obtain ⟨v,hv,p⟩ := tail
    rw [List.length_cons,Nat.pow_succ']
    refine ⟨i+2*v,by omega,?_⟩
    intro t
    constructor
    · intro g
      have gt := g
      rw [Tracks,bit] at gt
      have et : t=i+2*(t/2) := by omega
      obtain ⟨k,hk⟩ := (p (t/2)).mp (by rwa [← et])
      exact ⟨k,by rw [Nat.mul_assoc]; omega⟩
    · rintro ⟨k,rfl⟩
      rw [Nat.mul_assoc 2 (2^bs.length),show i+2*v+2*(2^bs.length*k)=i+2*(v+2^bs.length*k) by omega]
      exact (p _).mpr ⟨k,rfl⟩

theorem oddCylinder (bs : List Bool) :
    ∃ R : Nat, 0<R ∧ R<2^(true::bs).length ∧ R%2=1 ∧ ∀ s : Nat, 0<s →
      (Tracks initial s (27*s-1) (true::bs) ↔ ∃ k:Nat, s=R+2^(true::bs).length*k) := by
  obtain ⟨r,hr,g⟩ := cylinder (true::bs) initial 1 1 26 27 (by decide) (by decide)
  have tr := (g r).mpr ⟨0,by simp⟩
  rw [Tracks] at tr
  have pp := tr.1
  change (1+1*r)%2=1 at pp
  have bound : 1+r<2^(true::bs).length := by
    rw [List.length_cons,Nat.pow_succ'] at hr ⊢
    omega
  refine ⟨1+r,by omega,bound,by omega,?_⟩
  intro s hs
  have z := g (s-1)
  rw [show 1+1*(s-1)=s by omega,show 26+27*(s-1)=27*s-1 by omega] at z
  rw [z]
  constructor <;> rintro ⟨k,hk⟩ <;> exact ⟨k,by omega⟩

theorem terminalWord (bs : List Bool) (ok : run initial (true::bs)=hit) :
    ∃ r:Nat, 0<r ∧ r<2^(true::bs).length ∧ r%2=1 ∧ ∀ k:Nat,
      let s := r+2^(true::bs).length*k
      orbit s (true::bs).length = orbit (27*s-1) (true::bs).length ∧ Q s := by
  obtain ⟨r,hp,hr,ho,h⟩ := oddCylinder bs
  refine ⟨r,hp,hr,ho,?_⟩
  intro k
  let s := r+2^(true::bs).length*k
  have pos : 0<s := by unfold s; omega
  have t := (h s pos).mpr ⟨k,rfl⟩
  exact ⟨meet (initialRel pos) t ok, sound pos t ok⟩

theorem control : run initial [true,true,false,false,true,true,false,true] = hit := by decide +kernel

end QAutomaton
