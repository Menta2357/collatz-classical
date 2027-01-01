import C3EvenBridge
namespace C3EvenCRT
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Q19All (low)
open QAutomaton
open C3Terminal (End)
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

def lowPlus : Prog := ⟨low.a+1,low.d⟩
private theorem oddmul {x y : Nat} (hx : x%2=1) (hy : y%2=1) : x*y%2=1 := by
  rw [Nat.mul_mod,hx,hy]
private theorem odd3 (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact oddmul ih (by decide)

-- Lift a linear congruence by one bit, preserving a nonnegative quotient.
private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩ := ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega,hv]
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,← Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]

private theorem line {A D r m x v : Nat} (e : A+D*x=r+m*v) (s : Nat) :
    A+D*(x+m*s)=r+m*(v+D*s) := by
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add m v, Nat.add_assoc]
  congr 1
  ac_rfl



private theorem liftCRT (h L r : Nat) :
    ∃ t, ∀ v, ∃ d k, lowPlus.at (t+2^(h+L)*v)=2^h*d ∧ 3^h*d=r+2^L*k := by
  obtain ⟨a,d,ea⟩ := solve lowPlus.a lowPlus.d 0 h (by decide)
  have ha (i : Nat) := line ea i
  simp only [Nat.zero_add] at ha
  obtain ⟨b,k,e⟩ := solve (3^h*d) (3^h*lowPlus.d) r L (oddmul (odd3 _) (by decide))
  refine ⟨a+2^h*b,fun v => ?_⟩
  let i := b+2^L*v
  refine ⟨d+lowPlus.d*i,k+3^h*lowPlus.d*v,?_,?_⟩
  · rw [Nat.pow_add,Nat.mul_assoc, Nat.add_assoc,← Nat.mul_add]
    exact ha i
  · rw [Nat.mul_add,← Nat.mul_assoc (3^h) lowPlus.d]
    exact line e v


private theorem propagate (r : Nat) (bs : List Bool)
    (g : Tracks ⟨2,2⟩ r (9*r+2) bs) (v : Nat) : Tracks ⟨2,2⟩ (r+2^bs.length*v) (9*(r+2^bs.length*v)+2) bs := by
  obtain ⟨a,_,f⟩ := cylinder bs ⟨2,2⟩ r 1 (9*r+2) 9 (by decide) (by decide)
  have z0 := f 0
  simp only [Nat.mul_zero,Nat.add_zero] at z0
  obtain ⟨i,ei⟩ := z0.mp g
  have ea : a=0 := by omega
  have tr := (f (2^bs.length*v)).mpr ⟨v,by rw [ea,Nat.zero_add]⟩
  rw [Nat.one_mul,show 9*r+2+9*(2^bs.length*v)=9*(r+2^bs.length*v)+2 by omega] at tr
  exact tr

private theorem end79 (k : Nat) : End (79+512*k) := by
  let bs := true::ShadowQOdd.testTail
  have g : Tracks ⟨2,2⟩ 59 (9*59+2) bs := ShadowQOdd.control.2
  have ok : run ⟨2,2⟩ bs=hit := ShadowQOdd.control.1
  have tr := propagate 59 bs g (3*k)
  refine ⟨59+128*(3*k),bs,by omega,?_,ok⟩
  exact tr

private theorem end13451 (k : Nat) : End (13451+16384*k) := by
  let bs := false::ShadowQEven.testTail
  have g : Tracks ⟨2,2⟩ 1896 (9*1896+2) bs := ShadowQEven.control.2
  have ok : run ⟨2,2⟩ bs=hit := ShadowQEven.control.1
  have tr := propagate 1896 bs g (2+3*k)
  refine ⟨1896+4096*(2+3*k),bs,by omega,?_,ok⟩
  exact tr

theorem all79Terminal (n : Nat) :
    ∃ w, ∀ v, ∃ d, lowPlus.at (w+2^(n+9)*v)=2^n*d ∧
      End (3^n*d) ∧ (3^n*d)%512=79 := by
  obtain ⟨w,g⟩ := liftCRT n 9 79
  refine ⟨w,fun v => ?_⟩
  obtain ⟨d,k,e,ek⟩ := g v
  exact ⟨d,e,by rw [ek]; exact end79 k,by omega⟩

theorem all13451Terminal (n : Nat) :
    ∃ w, ∀ v, ∃ d, lowPlus.at (w+2^(n+14)*v)=2^n*d ∧
      End (3^n*d) ∧ (3^n*d)%16384=13451 := by
  obtain ⟨w,g⟩ := liftCRT n 14 13451
  refine ⟨w,fun v => ?_⟩
  obtain ⟨d,k,e,ek⟩ := g v
  exact ⟨d,e,by rw [ek]; exact end13451 k,by omega⟩
end C3EvenCRT
