import K16TripleSymm
import K16Q64
import Offset2Expanded
import K17T641Current

namespace ExpandedK16
open Phase85Unweighted CentralBridge K16Q64
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

-- These predicates expose only the requested branches. No coalescence is assumed.
def Seed (c : Nat) : Prop := c%8192=2337 ∨ c%8192=3361 ∨ c%8192=7457
def Domain (u h a b t : Nat) : Prop :=
  1 ≤ h ∧ 243*z.at u+86=2^(5+2*h)*b ∧
  3^(h+2)*b=1+2^(5+2*a)*t ∧ Seed (3^a*t)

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

private theorem stepIndex (h a : Nat) : 23+2*h+2*a=(5+2*h)+((5+2*a)+13) := by omega

theorem crt (h a c : Nat) (hh : 1 ≤ h) (hc : Seed c) :
    ∃ u₀ : Nat, ∀ w : Nat, ∃ b t : Nat,
      Domain (u₀+2^(23+2*h+2*a)*w) h a b t ∧ (3^a*t)%8192=c%8192 := by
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
  obtain ⟨v,k,K⟩ := solve (3^a*t₀) f c 13 of'
  refine ⟨x+l*(y+m*v),fun w => ?_⟩
  let j := v+8192*w
  let i := y+m*j
  have step : 2^(23+2*h+2*a)=l*(m*8192) := by
    rw [show 23+2*h+2*a=(5+2*h)+((5+2*a)+13) by exact stepIndex h a,Nat.pow_add,
      Nat.pow_add 2 (5+2*a)]
  have eu : x+l*(y+m*v)+2^(23+2*h+2*a)*w=x+l*i := by
    rw [step]
    dsimp only [i,j]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eu]
  have ek : 3^a*(t₀+e*j)=c+8192*(k+f*w) := by
    rw [Nat.mul_add,← Nat.mul_assoc (3^a) e j]
    exact line K w
  have er : (3^a*(t₀+e*j))%8192=c%8192 := by
    rw [ek,Nat.add_mod,Nat.mul_mod 8192, Nat.mod_self, Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  refine ⟨b₀+d*i,t₀+e*j,⟨hh,?_,?_,?_⟩,er⟩
  · have ee := line E i
    rw [Nat.zero_add] at ee
    dsimp only [z,Prog.at]
    rw [Nat.mul_add,← Nat.mul_assoc 243, Nat.add_right_comm]
    exact ee
  · rw [Nat.mul_add,← Nat.mul_assoc (3^(h+2)) d i]
    exact line H j
  · unfold Seed at hc ⊢
    rw [er]
    exact hc

-- Terminal witnesses for the two original, non-expanded Lift37 calls.
private theorem atEven (p l v : Nat) (e : p=1+4^l*v)
    (r : (1+3^l*v)%16=2) (ok : ReverseQ64.Terminal (6*((1+3^l*v)/16))) :
    Lift37Q64.Guard p := by
  let k := (1+3^l*v)/16
  have eq : 1+3^l*v=16*k+2 := by unfold k; omega
  refine ⟨l,v,e,Or.inr ⟨4*k,by omega,?_⟩⟩
  refine ⟨0,12*k+1,6*k+1,by simp only [Nat.pow_zero,Nat.one_mul]; omega,by simp only [Nat.pow_zero,Nat.one_mul]; omega,?_⟩
  exact Or.inl ⟨0,6*k,by simp only [Nat.pow_zero,Nat.one_mul]; omega,by simpa only [Nat.pow_zero,Nat.one_mul] using ok⟩

private theorem terminalStep (x d w : Nat) (hx : ReverseQ64.Terminal x) (hd : d%64=0) :
    ReverseQ64.Terminal (x+d*w) := by
  unfold ReverseQ64.Terminal at *
  have eq : (x+d*w)%64=x%64 := by
    rw [Nat.add_mod,Nat.mul_mod d w,hd,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  rw [eq]
  exact hx

private theorem seedLine (c w : Nat) (l r : Nat)
    (e : c=1+32*l) (f : 3*c=1+2*r)
    (el : (1+9*l)%16=2) (er : (1+r)%16=2)
    (hl : ReverseQ64.Terminal (6*((1+9*l)/16)))
    (hr : ReverseQ64.Terminal (6*((1+r)/16))) :
    Lift37Q64.Guard ((1+(c+16384*w))/2) ∧
    Lift37Q64.Guard ((1+3*(c+16384*w))/2) := by
  constructor
  · apply atEven _ 2 (l+512*w)
    · change _ = 1+16*(l+512*w)
      omega
    · change (1+9*(l+512*w))%16=2
      omega
    · change ReverseQ64.Terminal (6*((1+9*(l+512*w))/16))
      rw [show 6*((1+9*(l+512*w))/16)=6*((1+9*l)/16)+1728*w by omega]
      exact terminalStep _ _ _ hl (by decide)
  · apply atEven _ 0 (r+24576*w)
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]
      rw [show 6*((1+(r+24576*w))/16)=6*((1+r)/16)+9216*w by omega]
      exact terminalStep _ _ _ hr (by decide)

theorem inner (c : Nat) (hc : Seed c) :
    Lift37Q64.Guard ((1+c)/2) ∧ Lift37Q64.Guard ((1+3*c)/2) := by
  have split : c%16384=2337 ∨ c%16384=3361 ∨ c%16384=7457 ∨
      c%16384=10529 ∨ c%16384=11553 ∨ c%16384=15649 := by
    unfold Seed at hc
    omega
  rcases split with h|h|h|h|h|h
  · have eq : c=2337+16384*(c/16384) := by omega
    rw [eq]
    exact seedLine 2337 (c/16384) 73 3505 (by decide) (by decide) (by decide) (by decide)
      (by unfold ReverseQ64.Terminal; decide) (by unfold ReverseQ64.Terminal; decide)
  · have eq : c=3361+16384*(c/16384) := by omega
    rw [eq]
    exact seedLine 3361 (c/16384) 105 5041 (by decide) (by decide) (by decide) (by decide)
      (by unfold ReverseQ64.Terminal; decide) (by unfold ReverseQ64.Terminal; decide)
  · have eq : c=7457+16384*(c/16384) := by omega
    rw [eq]
    exact seedLine 7457 (c/16384) 233 11185 (by decide) (by decide) (by decide) (by decide)
      (by unfold ReverseQ64.Terminal; decide) (by unfold ReverseQ64.Terminal; decide)
  · have eq : c=10529+16384*(c/16384) := by omega
    rw [eq]
    exact seedLine 10529 (c/16384) 329 15793 (by decide) (by decide) (by decide) (by decide)
      (by unfold ReverseQ64.Terminal; decide) (by unfold ReverseQ64.Terminal; decide)
  · have eq : c=11553+16384*(c/16384) := by omega
    rw [eq]
    exact seedLine 11553 (c/16384) 361 17329 (by decide) (by decide) (by decide) (by decide)
      (by unfold ReverseQ64.Terminal; decide) (by unfold ReverseQ64.Terminal; decide)
  · have eq : c=15649+16384*(c/16384) := by omega
    rw [eq]
    exact seedLine 15649 (c/16384) 489 23473 (by decide) (by decide) (by decide) (by decide)
      (by unfold ReverseQ64.Terminal; decide) (by unfold ReverseQ64.Terminal; decide)

theorem expandedPair (a t : Nat) (hs : Seed (3^a*t)) :
    Offset2Expanded.Guard (1+4^a*t) ∧ Offset2Expanded.Guard (1+4^a*(3*t)) := by
  obtain ⟨hl,hr⟩ := inner _ hs
  have par : (3^a*t)%2=1 := by unfold Seed at hs; omega
  constructor
  · exact ⟨a,t,rfl,Or.inl ⟨(1+3^a*t)/2,by omega,hl⟩⟩
  · refine ⟨a,3*t,rfl,Or.inl ⟨(1+3*(3^a*t))/2,?_,hr⟩⟩
    rw [show 3^a*(3*t)=3*(3^a*t) by ac_rfl]
    omega

-- Branch-only witnesses; the new calls go strictly down to Offset2Expanded.
def G3 (p : Nat) : Prop := ∃ k h b q v j : Nat,
  p=4*k+2 ∧ 3*k+2=1+4^h*b ∧ 1+3^h*b=2*q ∧
  q=1+4*v ∧ 1+3*v=4*j+2 ∧ Offset2Expanded.Guard (3*j+2)
def G2 (p : Nat) : Prop := ∃ l b k r : Nat,
  p=1+4^l*b ∧ 1+3^l*b=16*k+12 ∧ 9*k+8=2*r ∧ Offset2Expanded.Guard r

private theorem outer (h a b t m : Nat)
    (em : 9*m=1+8*(4^h*b))
    (et : 9*(3^h*b)=1+32*(4^a*t))
    (hs : Seed (3^a*t)) :
    ForwardQ64.MinusGuard (9*m) ∧ G2 ((9*m+1)/2) ∧ G3 ((3*m+1)/2) := by
  obtain ⟨left,right⟩ := expandedPair a t hs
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

theorem guards (u h a b t : Nat) (dom : Domain u h a b t) :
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
  refine ⟨g,by rw [yz]; omega,outer h a b t _ (by omega) ?_ hs⟩
  rw [← ht,Nat.pow_add,show (3:Nat)^2=9 by decide]
  ac_rfl

-- Local copies of the private separation lemmas in K17T641Current.
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
private theorem outsideDelta (b d t : Nat) (hg : AvoidGate b d)
    (ph : (b+d*t)%2048≠1021) : ¬Delta (b+d*t) := by
  have no (x y v : Nat) (mem : (x,y) ∈ gateRows) (hxy : x<y) (eq : b+d*t=x+y*v) : False := by
    apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hg (x,y) mem))
    rw [eq]
    rw [Nat.add_mod x (y*v) y, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hxy
  rintro ((v7|six|nine)|recent)
  · exact ph (PortV7TerminalWideUnion.candidatePhase _ v7)
  · obtain ⟨p,v,eq⟩ := six
    cases p <;> simp only [SixGate.origin] at eq
    · exact no 2089 7247757312 v (by decide) (by decide) eq
    · exact no 2587 463856467968 v (by decide) (by decide) eq
    · exact no 2427 28991029248 v (by decide) (by decide) eq
    · exact no 2661 463856467968 v (by decide) (by decide) eq
    · exact no 2593 463856467968 v (by decide) (by decide) eq
    · exact no 2203 463856467968 v (by decide) (by decide) eq
  · obtain ⟨p,v,eq⟩ := nine
    cases p <;> simp only [RankGate.origin] at eq
    · exact no 2251 463856467968 v (by decide) (by decide) eq
    · exact no 2347 463856467968 v (by decide) (by decide) eq
    · exact no 2367 463856467968 v (by decide) (by decide) eq
    · exact no 2517 463856467968 v (by decide) (by decide) eq
    · exact no 2521 463856467968 v (by decide) (by decide) eq
    · exact no 2571 463856467968 v (by decide) (by decide) eq
    · exact no 2395 463856467968 v (by decide) (by decide) eq
    · exact no 2557 463856467968 v (by decide) (by decide) eq
    · exact no 2433 463856467968 v (by decide) (by decide) eq

  · apply ph
    rcases recent with ((⟨t,_,e⟩|⟨t,e⟩)|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩)|⟨t,_,e⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22] at e
    all_goals omega

private theorem prior_extra_phase {i : Nat} (h : K17FirstTwo.Extra i) : i%2048=167 := by
  rcases h with (v|x|p|f)|⟨n,rfl⟩
  · exact V16K17.phase v
  · exact XHK17.phase x
  · exact PortXHK17.phase p
  · exact FiveXHK17.phase f
  · dsimp [PartitionK17.org,InputK17.org,Early146.mt]
    omega

-- Every open dependency must be retained by the active parent and outside phase 167.
def BelowParent (a : Nat) := ∀ j, LiveNow j → ¬K17FirstTwo.Candidate j →
  j%2048≠167 → NewDown a j → Transfer j

theorem leaves (u : Nat) (get : BelowParent (A.at u)) :
    Transfer (B.at u) ∧ Transfer (I.at u) ∧ Transfer (J.at u) ∧ Transfer (P.at u) := by
  have supply (p : Prog)
      (ok : Var167.checkLeaf (999999,999999) p)
      (price : AutoRank.check weights522 ⟨A.a,A.d,p.a,p.d⟩ = true)
      (off : p.at u%2048≠167 ∧ p.at u%2048≠1021)
      (gate : JointGate92V7Last22Guard.AvoidGate p.a p.d) : Transfer (p.at u) := by
    apply Var167.port ok
    rintro i live old rfl _
    refine get _ live ?_ off.1 ?_
    · rintro (prior|priorExtra)
      · rcases prior with ((((c|j)|j|j)|delta)|e)
        · rcases LTwoK17.splitAll c with x|y
          · exact old x
          · exact off.1 (LTwoK17.phaseAll y)
        · exact off.2 (LTwoK17.phaseJ j)
        · obtain ⟨v,e⟩ := j
          apply off.2
          unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
          omega
        · obtain ⟨v,_,e⟩ := j
          apply off.2
          unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
          omega
        · exact outsideDelta p.a p.d u gate off.2 delta
        · exact off.1 (JointK17.phase e)
      · exact off.1 (prior_extra_phase priorExtra)
    · exact AutoRank.sound weights522 ⟨A.a,A.d,p.a,p.d⟩ price u
  refine ⟨supply B ?_ ?_ ?_ ?_,supply I ?_ ?_ ?_ ?_,supply J ?_ ?_ ?_ ?_,
    supply P ?_ ?_ ?_ ?_⟩
  all_goals first | decide +kernel | (dsimp only [B,I,K16Q64.J,P,Prog.at]; omega)
end ExpandedK16

namespace ExpandedK16
open Phase85Unweighted CentralBridge K16Q64 K16ExpandedSymm
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 400000
set_option maxRecDepth 16384

theorem transfer (u h a b t : Nat) (dom : Domain u h a b t)
    (get : BelowParent (A.at u)) : Transfer (A.at u) := by
  let m := K16Q64.y.at u/4
  obtain ⟨g,ey,g1,g2,g3⟩ := guards u h a b t dom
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
end ExpandedK16
