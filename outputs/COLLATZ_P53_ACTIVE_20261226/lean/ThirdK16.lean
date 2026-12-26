import ExpandedK16
namespace ThirdK16
open Phase85Unweighted CentralBridge K16Q64 K16ExpandedSymm
open CollatzCharacterBridge.CoberturaInverted
open ExpandedK16 (BelowParent leaves G2 G3)
set_option maxHeartbeats 600000
set_option maxRecDepth 16384

def Branch (l c : Nat) : Prop :=
  2 ≤ l ∧ ∃ d : Nat, c = 1+2*4^l*d ∧ (3^l*d)%128=49

def Domain (u h a b t l : Nat) : Prop :=
  1 ≤ h ∧ 243*z.at u+86=2^(5+2*h)*b ∧
  3^(h+2)*b=1+2^(5+2*a)*t ∧ Branch l (3^a*t)

-- The old binary lifting lemmas are private. Keep their proofs local.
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

private theorem period (l : Nat) : 2^(8+2*l)=2*4^l*128 := by
  rw [Nat.pow_add,Nat.pow_mul]
  change 256*4^l=2*4^l*128
  omega

private theorem seed (l : Nat) (hl : 2≤l) :
    ∃ c : Nat, ∀ w : Nat, Branch l (c+2^(8+2*l)*w) := by
  obtain ⟨d,k,e⟩ := solve 0 (3^l) 49 7 (odd3 l)
  rw [Nat.zero_add] at e
  refine ⟨1+2*4^l*d,fun w => ⟨hl,d+128*w,?_,?_⟩⟩
  · rw [period,Nat.mul_add (2*4^l) d,Nat.add_assoc,Nat.mul_assoc (2*4^l) 128]
  · rw [Nat.mul_add,e,show 3^l*(128*w)=128*(3^l*w) by ac_rfl]
    change (49+128*k+128*(3^l*w))%128=49
    omega

private theorem stepIndex (h a l : Nat) :
    18+2*h+2*a+2*l=(5+2*h)+((5+2*a)+(8+2*l)) := by omega

theorem crt (h a L : Nat) (hh : 1≤h) (hl : 2≤L) :
    ∃ u₀ : Nat, ∀ w : Nat, ∃ b t : Nat,
      Domain (u₀+2^(18+2*h+2*a+2*L)*w) h a b t L := by
  obtain ⟨c,hc⟩ := seed L hl
  let d := 243*1350851717672992089
  let e := 3^(h+2)*d
  let f := 3^a*e
  let l := 2^(5+2*h)
  let m := 2^(5+2*a)
  have od : d%2=1 := by unfold d; decide +kernel
  have oe : e%2=1 := oddmul (odd3 _) od
  have of' : f%2=1 := oddmul (odd3 _) oe
  obtain ⟨x,b₀,E⟩ := solve (243*675426114275250496+86) d 0 (5+2*h) od
  obtain ⟨y,t₀,H⟩ := solve (3^(h+2)*b₀) e 1 (5+2*a) oe
  obtain ⟨v,k,K⟩ := solve (3^a*t₀) f c (8+2*L) of'
  refine ⟨x+l*(y+m*v),fun w => ?_⟩
  let j := v+2^(8+2*L)*w
  let i := y+m*j
  have step : 2^(18+2*h+2*a+2*L)=l*(m*2^(8+2*L)) := by
    rw [show 18+2*h+2*a+2*L=(5+2*h)+((5+2*a)+(8+2*L)) by exact stepIndex h a L,Nat.pow_add,
      Nat.pow_add 2 (5+2*a)]
  have eu : x+l*(y+m*v)+2^(18+2*h+2*a+2*L)*w=x+l*i := by
    rw [step]
    dsimp only [i,j]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eu]
  have ek : 3^a*(t₀+e*j)=c+2^(8+2*L)*(k+f*w) := by
    rw [Nat.mul_add,← Nat.mul_assoc (3^a) e j]
    exact line K w
  refine ⟨b₀+d*i,t₀+e*j,hh,?_,?_,?_⟩
  · have ee := line E i
    rw [Nat.zero_add] at ee
    dsimp only [z,Prog.at]
    rw [Nat.mul_add,← Nat.mul_assoc 243, Nat.add_right_comm]
    exact ee
  · rw [Nat.mul_add,← Nat.mul_assoc (3^(h+2)) d i]
    exact line H j
  · rw [ek]; exact hc _

theorem inner (l c : Nat) (hs : Branch l c) :
    Lift37Q64.Guard ((1+c)/2) ∧ Lift37Q64.Guard ((1+3*c)/2) := by
  obtain ⟨hl,d,ec,hx⟩ := hs
  let w := 3^l*d/128
  have ex : 3^l*d=49+128*w := by unfold w; omega
  have eq : c=1+2*(4^l*d) := by rw [ec,Nat.mul_assoc]
  constructor
  · refine ⟨l,d,by omega,Or.inr ⟨12+32*w,by omega,?_⟩⟩
    refine ⟨0,37+96*w,19+48*w,?_,?_,Or.inr ⟨9+24*w,by omega,?_⟩⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · exact Or.inl ⟨14+36*w,by omega,0,15+36*w,
        by simp only [Nat.pow_zero,Nat.one_mul]; omega,
        Or.inl (by simp only [Nat.pow_zero,Nat.one_mul]; omega)⟩
  · obtain ⟨n,en⟩ := Nat.exists_eq_add_of_le hl
    have e4 : 4^l*d=16*(4^n*d) := by rw [en,Nat.pow_add,Nat.mul_assoc]
    have e3 : 3^l*d=9*(3^n*d) := by rw [en,Nat.pow_add,Nat.mul_assoc]
    refine ⟨0,1+48*(4^n*d),?_,Or.inr ⟨12*(4^n*d),?_,?_⟩⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · refine ⟨0,1+36*(4^n*d),1+18*(4^n*d),?_,?_,Or.inl ⟨n,18*d,?_,?_⟩⟩
      · simp only [Nat.pow_zero,Nat.one_mul]; omega
      · simp only [Nat.pow_zero,Nat.one_mul]; omega
      · rw [show 4^n*(18*d)=18*(4^n*d) by ac_rfl]
      · rw [show 3^n*(18*d)=18*(3^n*d) by ac_rfl]
        unfold ReverseQ64.Terminal
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))

theorem expandedPair (a t l : Nat) (hs : Branch l (3^a*t)) :
    Offset2Expanded.Guard (1+4^a*t) ∧ Offset2Expanded.Guard (1+4^a*(3*t)) := by
  obtain ⟨hl,hr⟩ := inner _ _ hs
  have par : (3^a*t)%2=1 := by
    obtain ⟨_,d,eq,_⟩ := hs
    rw [eq,Nat.mul_assoc]; omega
  constructor
  · exact ⟨a,t,rfl,Or.inl ⟨(1+3^a*t)/2,by omega,hl⟩⟩
  · refine ⟨a,3*t,rfl,Or.inl ⟨(1+3*(3^a*t))/2,?_,hr⟩⟩
    rw [show 3^a*(3*t)=3*(3^a*t) by ac_rfl]
    omega

private theorem outer (h a b t m l : Nat)
    (em : 9*m=1+8*(4^h*b))
    (et : 9*(3^h*b)=1+32*(4^a*t))
    (hs : Branch l (3^a*t)) :
    ForwardQ64.MinusGuard (9*m) ∧ G2 ((9*m+1)/2) ∧ G3 ((3*m+1)/2) := by
  obtain ⟨left,right⟩ := expandedPair a t l hs
  let q := (1+3^h*b)/2
  have eq : 1+3^h*b=2*q := by unfold q; omega
  have hq : q%16=13 := by omega
  have e3 : 3^(h+1)*b=3*(3^h*b) := by rw [Nat.pow_succ]; ac_rfl
  have e4 : 4^(h+1)*b=4*(4^h*b) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨⟨h+1,2*b,?_,?_⟩,?_,?_⟩
  · rw [show 4^(h+1)*(2*b)=2*(4^(h+1)*b) by ac_rfl,e4]
    omega
  · rw [show 3^(h+1)*(2*b)=2*(3^(h+1)*b) by ac_rfl,e3]
    unfold ReverseQ64.Terminal
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · refine ⟨h+1,b,(6*q-14)/16,1+4^a*(3*t),by omega,by omega,?_,right⟩
    rw [show 4^a*(3*t)=3*(4^a*t) by ac_rfl]
    omega
  · refine ⟨((3*m+1)/2)/4,h,b,q,q/4,(1+3*(q/4))/4,by omega,by omega,eq,by omega,by omega,?_⟩
    rw [show 3*((1+3*(q/4))/4)+2=1+4^a*t by omega]
    exact left

private theorem bits (h b : Nat) :
    2^(5+2*h)*b=32*(4^h*b) := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]

private theorem target (x w : Nat) (e : 243*x+86=128*w) :
    ReverseQ64.GoodQ x ∧ 4*((27*x+10)/4)=27*x+10 := by
  have hx : x=46+128*(x/128) := by
    have hh : x+128*(112*x+40)=128*(59*w)+46 := by omega
    omega
  refine ⟨⟨11+32*(x/128),0,34+96*(x/128),by omega,?_,?_⟩,by omega⟩
  · simp only [Nat.pow_zero,Nat.one_mul]; omega
  · simp only [Nat.pow_zero,Nat.one_mul]
    unfold ReverseQ64.Terminal
    omega

theorem guards (u h a b t l : Nat) (dom : Domain u h a b t l) :
    let m := (K16Q64.y.at u)/4
    K16Q64.guard u ∧ K16Q64.y.at u=4*m ∧
    ForwardQ64.MinusGuard (9*m) ∧ G2 ((9*m+1)/2) ∧ G3 ((3*m+1)/2) := by
  obtain ⟨hh,hz,ht,hs⟩ := dom
  rw [bits] at hz ht
  have div4 : ∃ w, 4^h*b=4*w := by
    cases h with
    | zero => omega
    | succ i => exact ⟨4^i*b,by rw [Nat.pow_succ]; ac_rfl⟩
  obtain ⟨w,ew⟩ := div4
  have hx : 243*z.at u+86=128*w := by rw [hz,ew]; omega
  obtain ⟨g,ey⟩ := target _ _ hx
  have yz : K16Q64.y.at u=27*z.at u+10 := by
    dsimp only [K16Q64.y,K16Q64.z,Prog.at]
    omega
  refine ⟨g,by rw [yz]; omega,outer h a b t _ l (by omega) ?_ hs⟩
  rw [← ht,Nat.pow_add,show (3:Nat)^2=9 by decide]
  ac_rfl

theorem transfer (u h a b t l : Nat) (dom : Domain u h a b t l)
    (get : BelowParent (A.at u)) : Transfer (A.at u) := by
  let m := K16Q64.y.at u/4
  obtain ⟨g,ey,g1,g2,g3⟩ := guards u h a b t l dom
  have odd : m%2=1 := by
    have ez := dom.2.1
    rw [bits] at ez
    have yz : K16Q64.y.at u=27*z.at u+10 := by
      dsimp only [K16Q64.y,K16Q64.z,Prog.at]
      omega
    change K16Q64.y.at u=4*m at ey
    have emp : 9*m=1+8*(4^h*b) := by omega
    have md := congrArg (fun x : Nat => x%2) emp
    simpa only [Nat.mul_mod 9 m 2, Nat.add_mod 1 (8*(4^h*b)) 2,
      Nat.mul_mod 8 (4^h*b) 2, show 9%2=1 by decide,show 8%2=0 by decide,
      Nat.one_mul,Nat.zero_mul,Nat.mod_mod,Nat.zero_mod,Nat.add_zero,show 1%2=1 by decide] using md
  have o1 : OuterGuard (9*m) := by
    have pos : 0<m := by omega
    exact ⟨0,9*m-1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,
      Or.inl (by rw [show 1+3^0*(9*m-1)=9*m by simp only [Nat.pow_zero,Nat.one_mul]; omega]; exact Or.inl g1)⟩
  have o2 : OuterGuard ((9*m+1)/2) := by
    obtain ⟨l,d,k,r,e,f,k2,hg⟩ := g2
    exact ⟨l,d,e,Or.inr (Or.inr ⟨k,r,f,k2,hg⟩)⟩
  have o3 : OuterGuard ((3*m+1)/2) := by
    obtain ⟨k,l,d,q,v,j,e,f,k2,k3,k4,hg⟩ := g3
    have st : StageGuard q := ⟨1,v,by simpa only [Nat.pow_one] using k3,
      Or.inr ⟨j,by simpa only [Nat.pow_one] using k4,hg⟩⟩
    have es : EvenStageGuard (3*k+2) := ⟨l,d,q,f,k2,st⟩
    exact ⟨0,4*k+1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,
      Or.inr (Or.inl ⟨k,by simp only [Nat.pow_zero,Nat.one_mul]; omega,es⟩)⟩
  have triple := K16TripleSymm.triple m odd o1 o2 o3
  have l := shift_meet ⟨11,12⟩ 2 ⟨26,27⟩ 0 (by decide +kernel) (m-1)
  have r := shift_meet ⟨1,1⟩ 0 ⟨4,4⟩ 2 (by decide +kernel) (m-1)
  dsimp only [Prog.at] at l r
  change K16Q64.y.at u=4*m at ey
  rw [show 11+12*(m-1)=3*K16Q64.y.at u-1 by omega,
      show 26+27*(m-1)=27*m-1 by omega] at l
  rw [show 1+1*(m-1)=m by omega,show 4+4*(m-1)=K16Q64.y.at u by omega] at r
  obtain ⟨bb,ii,jj,pp⟩ := leaves u get
  exact K16Q64.conditional u g (fun x => r (triple (l x))) bb ii jj pp
end ThirdK16
