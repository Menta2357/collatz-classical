import C3EvenTotal
namespace C3Third
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open QAutomaton
open Q19All (low)
open Q19Point (GoodPoint congested decoder)
open P53Balance (weights522)
open C3EvenCRT (lowPlus)
open C3Terminal (End)
open Rest28Triple (Get)
open Q19Second (org)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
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

private theorem point (r m t : Nat) (h : t%m=r)
    (ok : congested (Q19All.slice r m)=[] ∧ AutoRank.high weights522 (Q19All.slice r m).a (Q19All.slice r m).d ≤ 567) :
    GoodPoint (Q19All.K.at t) := by
  have eq : Q19All.K.at t=(Q19All.slice r m).at (t/m) := by
    dsimp only [Q19All.slice,Prog.at]
    rw [Nat.mul_assoc, Nat.add_assoc,← Nat.mul_add,← h,Nat.mod_add_div]
  rw [eq,decoder]
  refine ⟨?_,?_,Nat.le_trans (AutoRank.upper weights522 _ _ _) ok.2⟩
  · dsimp [Q19All.slice,Q19All.K,Prog.at];omega
  · rw [ok.1];rfl

private theorem residue (w : Nat) : lowPlus.at w=3+57*w+64*(lowPlus.a/64+lowPlus.d/64*w) := by
  dsimp [lowPlus,low,Prog.at];omega

private def check (a : State) (x y : Nat) : List Bool → Bool
  | [] => true
  | b::bs => decide (x%2=b.toNat) &&
    (if swap a b then check (step a b) (F y) (F x) bs
     else check (step a b) (F x) (F y) bs)
private theorem checked (bs : List Bool) (a : State) (x y : Nat) :
    check a x y bs=true ↔ Tracks a x y bs := by
  induction bs generalizing a x y with
  | nil => simp [check,Tracks]
  | cons b bs ih =>
    by_cases sw : swap a b <;> simp only [check,Tracks,sw,if_true,if_false,Bool.and_eq_true,decide_eq_true_eq,ih]


private theorem end3447 (k : Nat) : End (3447+4096*k) := by
  let bs : List Bool := [true,false,true,true,false,false,true,true,false,true]
  have g : Tracks ⟨2,2⟩ 537 (9*537+2) bs :=
    (checked _ _ _ _).mp (by unfold bs; decide +kernel)
  have ok : run ⟨2,2⟩ bs=hit := by unfold bs; decide +kernel
  have tr := propagate 537 bs g (2+3*k)
  refine ⟨537+1024*(2+3*k),bs,by omega,?_,ok⟩
  exact tr

theorem point3447 {w n d : Nat} (hn : n≠2) (eq : lowPlus.at w=2^n*d)
    (g : (3^n*d)%4096=3447) : GoodPoint (Q19All.K.at (2*w)) := by
  rw [residue] at eq
  have hs : n=0 ∨ n=1 ∨ n=3 ∨ n=4 ∨ n=5 ∨ 6≤n := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|hi
  · exact point 40 128 (2*w) (by omega) (by decide +kernel)
  · exact point 94 128 (2*w) (by omega) (by decide +kernel)
  · exact point 26 128 (2*w) (by omega) (by decide +kernel)
  · exact point 42 128 (2*w) (by omega) (by decide +kernel)
  · exact point 10 128 (2*w) (by omega) (by decide +kernel)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.pow_add,Nat.mul_assoc] at eq
    exact point 74 128 (2*w) (by omega) (by decide +kernel)

theorem family3447 (n : Nat) (hn : n≠2) :
    ∃ w, ∀ v, Get (org (2*(w+2^(n+12)*v))) →
      Transfer (org (2*(w+2^(n+12)*v))) := by
  obtain ⟨w,g⟩ := liftCRT n 12 3447
  refine ⟨w,fun v get => ?_⟩
  obtain ⟨d,k,eq,ek⟩ := g v
  have mod : (3^n*d)%4096=3447 := by omega
  have e : End (3^n*d) := by rw [ek]; exact end3447 k
  have eql : low.at (w+2^(n+12)*v)+1=2^n*d := by
    rw [←eq]; dsimp [lowPlus,Prog.at]; omega
  have ok := point3447 hn eq mod
  exact C3EvenBridge.transferEven _ n d eql e ok get

theorem phase3447 {c : Nat} (h : c%4096=3447) : c%4=3 ∧ c%16≠3 := by omega
end C3Third
