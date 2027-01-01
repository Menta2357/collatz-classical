import CoberturaInverted
import Mathlib.Tactic

namespace MersenneGreedyInverse
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add shortcut shortcut_odd shortcut_even)
set_option maxHeartbeats 1500000

private theorem evenRun (b n : Nat) : orbit (2^b*n) b=n := by
  induction b with
  | zero => simp [orbit]
  | succ b ih =>
    have eq : 2^(b+1)*n=2*(2^b*n) := by rw [pow_succ]; ac_rfl
    have first := shortcut_even (x:=2^(b+1)*n) (by omega)
    rw [eq] at first
    have f : shortcut (2^(b+1)*n)=2^b*n := by rw [eq]; omega
    calc
      orbit (2^(b+1)*n) (b+1) = orbit (2^(b+1)*n) (1+b) := by congr 1; omega
      _ = orbit (shortcut (2^(b+1)*n)) b := orbit_add _ _ _
      _ = n := by rw [f]; exact ih

/-- In forward time: one odd shortcut, then k-1 even shortcuts. -/
def OddBack (n k p : Nat) : Prop :=
  0 < k ∧ p % 2 = 1 ∧ 3*p+1 = 2^k*n

/-- The least k gives the smallest odd predecessor of a positive n. -/
def Greedy (n p : Nat) : Prop :=
  (n%3=2 ∧ 3*p+1=2*n) ∨ (n%3=1 ∧ 3*p+1=4*n)

theorem oddBack_physical {n k p : Nat} (h : OddBack n k p) : orbit p k = n := by
  obtain ⟨r,rfl⟩ : ∃ r, k=r+1 := ⟨k-1,by rcases h with ⟨hk,_,_⟩; omega⟩
  obtain ⟨_,hp,eq⟩ := h
  rw [pow_succ] at eq
  have f := shortcut_odd (x:=p) hp
  have first : shortcut p = 2^r*n := by
    rw [show 2^r*2*n=2*(2^r*n) by ring] at eq
    omega
  rw [show r+1=1+r by omega,orbit_add]
  change orbit (shortcut p) r=n
  rw [first]
  exact evenRun r n

private theorem minimum {n p : Nat} (h : Greedy n p) :
    ∃ k, OddBack n k p ∧ ∀ l q, OddBack n l q → k≤l := by
  rcases h with ⟨_,eq⟩ | ⟨phase,eq⟩
  · refine ⟨1,⟨by decide,by omega,by simpa using eq⟩,?_⟩
    intro l q hl
    exact hl.1
  · refine ⟨2,⟨by decide,by omega,by simpa using eq⟩,?_⟩
    intro l q hl
    obtain ⟨hl,_,e⟩ := hl
    by_contra hn
    have one : l=1 := by omega
    subst l
    norm_num at e
    omega

theorem oddBack_not_divisible {n k p : Nat} (h : OddBack n k p) : n%3≠0 := by
  intro zero
  have factor : n = 3 * (n / 3) := by omega
  have eq := h.2.2
  conv at eq => rhs; rw [factor]
  rw [show 2^k*(3*(n/3))=3*(2^k*(n/3)) by ring] at eq
  omega

theorem greedy_exact {n p : Nat} :
    Greedy n p ↔ ∃ k, OddBack n k p ∧ ∀ l q, OddBack n l q → k≤l := by
  refine ⟨minimum,?_⟩
  · rintro ⟨k,h,minimal⟩
    have nonzero := oddBack_not_divisible h
    have candidate : ∃ q, Greedy n q := by
      by_cases phase : n%3=2
      · exact ⟨(2*n-1)/3,.inl ⟨phase,by omega⟩⟩
      · exact ⟨(4*n-1)/3,.inr ⟨by omega,by omega⟩⟩
    obtain ⟨q,hq⟩ := candidate
    obtain ⟨l,hl,lmin⟩ := minimum hq
    have kl : k=l := Nat.le_antisymm (minimal _ _ hl) (lmin _ _ h)
    rw [←kl] at hl
    have pq : p=q := by have a := h.2.2; have b := hl.2.2; omega
    simpa [pq] using hq

theorem greedy_unique {n p q : Nat} (hp : Greedy n p) (hq : Greedy n q) : p=q := by
  rcases hp with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hq with ⟨_,_⟩ | ⟨_,_⟩ <;> omega

inductive Ray (root : Nat) : Nat → Prop
  | start : Ray root root
  | next {n p} : Ray root n → Greedy n p → Ray root p

/-- Ending with any number of inverse even steps is allowed. -/
def Candidate (root p : Nat) : Prop :=
  ∃ n e, Ray root n ∧ p=2^e*n

theorem ray_physical {root p : Nat} (r : Ray root p) : ∃ k, orbit p k=root := by
  induction r with
  | start => exact ⟨0,rfl⟩
  | next _ step ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl,_⟩ := greedy_exact.mp step
    exact ⟨l+k,by rw [orbit_add,oddBack_physical hl,hk]⟩

theorem candidate_physical {root p : Nat} (h : Candidate root p) :
    ∃ k, orbit p k=root := by
  obtain ⟨n,e,r,rfl⟩ := h
  obtain ⟨k,hk⟩ := ray_physical r
  exact ⟨e+k,by rw [orbit_add,evenRun,hk]⟩

def stem (m a : Nat) : Nat := 2^a*3^(m+1-a)-1
def u (s : Nat) : Nat := 2*s-1
def v (s : Nat) : Nat := (8*s-5)/3
def w (s : Nat) : Nat := (16*s-13)/9

private theorem stem_succ {m a : Nat} (ha : a≤m) :
    (stem m a)%3=2 ∧ 3*stem m (a+1)+1=2*stem m a := by
  unfold stem
  have h : m+1-a=(m+1-(a+1))+1 := by omega
  rw [h,pow_succ (3:Nat) (m+1-(a+1)),pow_succ (2:Nat) a]
  have p : 0 < 2^a * 3^(m+1-(a+1)) := by positivity
  have lhs : 2^a * (3^(m+1-(a+1))*3)=3*(2^a * 3^(m+1-(a+1))) := by ring
  have rhs : 2^a * 2 * 3^(m+1-(a+1))=2*(2^a * 3^(m+1-(a+1))) := by ring
  rw [lhs,rhs]
  exact ⟨by omega,by omega⟩

private theorem stem_last (m : Nat) : stem m (m+1)=u (2^m) := by
  simp [stem,u,pow_succ,Nat.mul_comm]

private theorem stem_large {m a : Nat} (ha : a≤m) : 3*2^m-1≤stem m a := by
  have he : m=a+(m-a) := by omega
  have ht : m+1-a=(m-a)+1 := by omega
  have hp := Nat.pow_le_pow_left (show 2≤3 by decide) (m-a)
  have hq := Nat.mul_le_mul_left (3*2^a) hp
  have hr : 2^m=2^a*2^(m-a) := by
    conv_lhs => rw [he,pow_add]
  rw [hr]
  unfold stem
  rw [ht,pow_succ]
  have rearrange : 2^a * (3^(m-a)*3)=3*2^a*3^(m-a) := by ring
  rw [rearrange,←Nat.mul_assoc]
  exact Nat.sub_le_sub_right hq 1

private theorem base_mod {m : Nat} (phase : m%18=4) : (2:Nat)^m%27=16 := by
  have hm : m=4+18*(m/18) := by omega
  conv in 2^m => rw [hm,pow_add,pow_mul]
  rw [Nat.mul_mod]
  have h : ((2:Nat)^18)^(m/18)%27=1 := by
    rw [Nat.pow_mod,show (2:Nat)^18%27=1 by decide,one_pow]
    decide
  rw [h]
  decide

private theorem tail {s : Nat} (hs : 16≤s) (phase : s%27=16) :
    Greedy (u s) (v s) ∧ Greedy (v s) (w s) ∧ (w s)%3=0 ∧
      s≤u s ∧ s≤v s ∧ s≤w s ∧ (u s)%9=4 ∧ (v s)%9=5 := by
  unfold Greedy u v w
  omega

private theorem stem_reached {m a : Nat} (h : a≤m+1) : Ray (stem m 0) (stem m a) := by
  induction a with
  | zero => exact .start
  | succ a ih =>
    exact .next (ih (by omega)) (.inl (stem_succ (by omega)))

/-- Closed description of the entire greedy ray, ending at a multiple of 3. -/
theorem ray_exact {m n : Nat} (phase : m%18=4) :
    Ray (stem m 0) n ↔
      (∃ a≤m, n=stem m a) ∨ n=u (2^m) ∨ n=v (2^m) ∨ n=w (2^m) := by
  have large : 16 ≤ (2:Nat)^m :=
    Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show 4≤m by omega)
  obtain ⟨uv,vw,stop,_,_,_,_,_⟩ := tail large (base_mod phase)
  constructor
  · intro h
    induction h with
    | start => exact .inl ⟨0,Nat.zero_le _,rfl⟩
    | next _ step ih =>
      rcases ih with ⟨a,ha,rfl⟩ | rfl | rfl | rfl
      · have equal := greedy_unique step (.inl (stem_succ ha))
        rw [equal]
        by_cases last : a=m
        · subst a
          exact .inr (.inl (stem_last m))
        · exact .inl ⟨a+1,by omega,rfl⟩
      · exact .inr (.inr (.inl (greedy_unique step uv)))
      · exact .inr (.inr (.inr (greedy_unique step vw)))
      · rcases step with ⟨phase,_⟩ | ⟨phase,_⟩ <;> omega
  · intro h
    have hu : Ray (stem m 0) (u (2^m)) := stem_last m ▸ stem_reached (Nat.le_refl (m+1))
    have hv := Ray.next hu uv
    rcases h with ⟨a,ha,rfl⟩ | rfl | rfl | rfl
    · exact stem_reached (by omega)
    · exact hu
    · exact hv
    · exact .next hv vw

private theorem stem_orbit {m a : Nat} (h : a≤m+1) :
    orbit (stem m a) a=stem m 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have eq := (stem_succ (m:=m) (a:=a) (by omega)).2
    have step : OddBack (stem m a) 1 (stem m (a+1)) :=
      ⟨by decide,by omega,by simpa using eq⟩
    calc
      orbit (stem m (a+1)) (a+1) = orbit (stem m (a+1)) (1+a) := by congr 1; omega
      _ = orbit (orbit (stem m (a+1)) 1) a := orbit_add _ _ _
      _ = stem m 0 := by rw [oddBack_physical step]; exact ih (by omega)

theorem anchor {i m : Nat} (entry : 9*i+7=2^m) : orbit (Y i) m=stem m 0 := by
  have eq : Y i=stem m m := by
    unfold Y stem
    rw [show m+1-m=1 by omega, pow_one]
    omega
  rw [eq]
  exact stem_orbit (by omega)

/-- Every candidate fails the price and is different from both lower arms. -/
theorem veto {i m p : Nat} (phase : m%18=4) (entry : 9*i+7=2^m)
    (h : Candidate (orbit (Y i) m) p) :
    0<p ∧ 16*i<9*(p+1) ∧ ∀ j < i, p≠X j ∧ p≠Y j := by
  rw [anchor entry] at h
  obtain ⟨n,e,r,rfl⟩ := h
  have large : 16 ≤ (2:Nat)^m :=
    Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show 4≤m by omega)
  obtain ⟨_,_,stop,lu,lv,lw,ru,rv⟩ := tail large (base_mod phase)
  have desc := ray_exact phase |>.mp r
  have low : 2^m≤n := by
    rcases desc with ⟨a,ha,rfl⟩ | rfl | rfl | rfl
    · have h := stem_large ha
      omega
    · exact lu
    · exact lv
    · exact lw
  have mul := Nat.mul_le_mul_right n (Nat.one_le_pow e 2 (by decide))
  rw [one_mul] at mul
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have hx : X j<2^m := by unfold X; omega
  have hy : Y j<3*2^m-1 := by unfold Y; omega
  refine ⟨by omega,?_⟩
  intro eq
  rcases desc with ⟨a,ha,rfl⟩ | rfl | rfl | rfl
  · have h := stem_large ha
    omega
  · have base : 4*2^m-2=2*u (2^m) := by unfold u; omega
    cases e with
    | zero => simp [Y] at eq; omega
    | succ e =>
      have he := Nat.mul_le_mul_right (u (2^m))
        (Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show 1≤e+1 by omega))
      norm_num at he
      omega
  · have base : 3*2^m-1≤2*v (2^m) := by unfold v; omega
    cases e with
    | zero => simp [Y] at eq; omega
    | succ e =>
      have he := Nat.mul_le_mul_right (v (2^m))
        (Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show 1≤e+1 by omega))
      norm_num at he
      omega
  · have mod3 : (2^e*w (2^m))%3=0 := by rw [Nat.mul_mod,stop,Nat.mul_zero]
    unfold Y at eq
    omega

theorem blocked {m : Nat} (phase : m%18=4) (k p : Nat) : ¬OddBack (w (2^m)) k p := by
  have large : 16 ≤ (2:Nat)^m :=
    Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show 4≤m by omega)
  have div := (tail large (base_mod phase)).2.2.1
  exact fun h => oddBack_not_divisible h div

/-- Every corridor contained in the given residue class leaves a veto witness. -/
theorem no_uniform (corridor : Nat → Prop) (subset : ∀ m, corridor m → m%162=4) :
    ¬ (∀ i m : Nat, 4≤m → m%6=4 → ¬corridor m → 9*i+7=2^m →
      ∃ p, Candidate (orbit (Y i) m) p ∧
        (9*(p+1)≤16*i ∨ ∃ j < i, p=X j ∨ p=Y j)) := by
  intro select
  have out : ¬corridor 22 := fun h => (by decide : 22%162≠4) (subset 22 h)
  obtain ⟨p,h,cert⟩ := select 466033 22 (by decide) (by decide) out (by decide)
  obtain ⟨_,price,arms⟩ := veto (by decide : 22%18=4) (by decide) h
  rcases cert with cheap | ⟨j,lt,hit | hit⟩
  · exact (Nat.not_le_of_lt price) cheap
  · exact (arms j lt).1 hit
  · exact (arms j lt).2 hit

end MersenneGreedyInverse
