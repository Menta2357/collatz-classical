import VariableK16
import ReverseAdaptiveQ64
namespace OddK16
open Phase85Unweighted CentralBridge RecursiveK16
open CollatzCharacterBridge.CoberturaInverted
open VariableK16 (Edge)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

-- Unmodified private helpers from VariableK16 (the imported API exposes only step).

private theorem normalize (l b : Nat) (g : E (1+3^l*b)) : E (1+4^l*b) := by
  induction l generalizing b with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul] using g
  | succ l ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at g ⊢
    have d := ih (3*b) g
    rw [show 4^l*(3*b)=3*(4^l*b) by ac_rfl] at d
    rw [show 4^l*(4*b)=4*(4^l*b) by ac_rfl]
    unfold E at d ⊢
    rw [show 3*(1+3*(4^l*b))-1=2+9*(4^l*b) by omega] at d
    rw [show 3*(1+4*(4^l*b))-1=2+12*(4^l*b) by omega]
    have left : Converges (2+12*(4^l*b)) ↔ Converges (2+9*(4^l*b)) :=
      ⟨shift_meet ⟨2,12⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) (4^l*b),
       shift_meet ⟨2,9⟩ 0 ⟨2,12⟩ 2 (by decide +kernel) (4^l*b)⟩
    have right : Converges (1+3*(4^l*b)) ↔ Converges (1+4*(4^l*b)) :=
      ⟨shift_meet ⟨1,3⟩ 0 ⟨1,4⟩ 2 (by decide +kernel) (4^l*b),
       shift_meet ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) (4^l*b)⟩
    exact left.trans (d.trans right)

private theorem minus (u : Nat) (g : ForwardQ64.MinusGuard u) : E u :=
  ⟨ShadowMacroSymm.minus u g, ForwardQ64.minus u g⟩


private theorem middle (k : Nat) (prev : E (139+162*k)) : E (986+1152*k) := by
  unfold E at prev ⊢
  rw [show 3*(139+162*k)-1=416+486*k by omega] at prev
  rw [show 3*(986+1152*k)-1=2957+3456*k by omega]
  have f0 : Converges (2957+3456*k) ↔ Converges (2218+2592*k) :=
    ⟨shift_meet ⟨2957,3456⟩ 2 ⟨2218,2592⟩ 0 (by decide +kernel) k,
     shift_meet ⟨2218,2592⟩ 0 ⟨2957,3456⟩ 2 (by decide +kernel) k⟩
  have f1 : Converges (2218+2592*k) ↔ Converges (1109+1296*k) :=
    ⟨shift_meet ⟨2218,2592⟩ 1 ⟨1109,1296⟩ 0 (by decide +kernel) k,
     shift_meet ⟨1109,1296⟩ 0 ⟨2218,2592⟩ 1 (by decide +kernel) k⟩
  have f2 : Converges (1109+1296*k) ↔ Converges (832+972*k) :=
    ⟨shift_meet ⟨1109,1296⟩ 2 ⟨832,972⟩ 0 (by decide +kernel) k,
     shift_meet ⟨832,972⟩ 0 ⟨1109,1296⟩ 2 (by decide +kernel) k⟩
  have f3 : Converges (832+972*k) ↔ Converges (416+486*k) :=
    ⟨shift_meet ⟨832,972⟩ 1 ⟨416,486⟩ 0 (by decide +kernel) k,
     shift_meet ⟨416,486⟩ 0 ⟨832,972⟩ 1 (by decide +kernel) k⟩
  have f4 : Converges (416+486*k) ↔ Converges (139+162*k) :=
    prev
  have f5 : Converges (139+162*k) ↔ Converges (278+324*k) :=
    ⟨shift_meet ⟨139,162⟩ 0 ⟨278,324⟩ 1 (by decide +kernel) k,
     shift_meet ⟨278,324⟩ 1 ⟨139,162⟩ 0 (by decide +kernel) k⟩
  have f6 : Converges (278+324*k) ↔ Converges (370+432*k) :=
    ⟨shift_meet ⟨278,324⟩ 0 ⟨370,432⟩ 2 (by decide +kernel) k,
     shift_meet ⟨370,432⟩ 2 ⟨278,324⟩ 0 (by decide +kernel) k⟩
  have f7 : Converges (370+432*k) ↔ Converges (740+864*k) :=
    ⟨shift_meet ⟨370,432⟩ 0 ⟨740,864⟩ 1 (by decide +kernel) k,
     shift_meet ⟨740,864⟩ 1 ⟨370,432⟩ 0 (by decide +kernel) k⟩
  have f8 : Converges (740+864*k) ↔ Converges (986+1152*k) :=
    ⟨shift_meet ⟨740,864⟩ 0 ⟨986,1152⟩ 2 (by decide +kernel) k,
     shift_meet ⟨986,1152⟩ 2 ⟨740,864⟩ 0 (by decide +kernel) k⟩
  exact f0.trans (f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8))))))))

private theorem triple (k : Nat) (prev : E (139+162*k)) : Q (219+256*k) := by
  have p1 : E (1971+2304*k) := by
    apply minus
    refine ⟨0,1970+2304*k,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]; unfold ReverseQ64.Terminal; omega
  have p3 : E (329+384*k) := by
    apply minus
    refine ⟨1,82+96*k,?_,?_⟩
    · simp only [Nat.pow_one]; omega
    · simp only [Nat.pow_one]; unfold ReverseQ64.Terminal; omega
  have p2 := middle k prev
  unfold E at p1 p2 p3
  rw [show 3*(1971+2304*k)-1=5912+6912*k by omega] at p1
  rw [show 3*(986+1152*k)-1=2957+3456*k by omega] at p2
  rw [show 3*(329+384*k)-1=986+1152*k by omega] at p3
  unfold Q E
  rw [show 4*(219+256*k)=876+1024*k by omega,
      show 3*(876+1024*k)-1=2627+3072*k by omega]
  have f0 : Converges (2627+3072*k) ↔ Converges (5912+6912*k) :=
    ⟨shift_meet ⟨2627,3072⟩ 2 ⟨5912,6912⟩ 0 (by decide +kernel) k,
     shift_meet ⟨5912,6912⟩ 0 ⟨2627,3072⟩ 2 (by decide +kernel) k⟩
  have f1 : Converges (5912+6912*k) ↔ Converges (1971+2304*k) :=
    p1
  have f2 : Converges (1971+2304*k) ↔ Converges (2957+3456*k) :=
    ⟨shift_meet ⟨1971,2304⟩ 1 ⟨2957,3456⟩ 0 (by decide +kernel) k,
     shift_meet ⟨2957,3456⟩ 0 ⟨1971,2304⟩ 1 (by decide +kernel) k⟩
  have f3 : Converges (2957+3456*k) ↔ Converges (986+1152*k) :=
    p2
  have f4 : Converges (986+1152*k) ↔ Converges (329+384*k) :=
    p3
  have f5 : Converges (329+384*k) ↔ Converges (219+256*k) :=
    ⟨shift_meet ⟨329,384⟩ 0 ⟨219,256⟩ 1 (by decide +kernel) k,
     shift_meet ⟨219,256⟩ 1 ⟨329,384⟩ 0 (by decide +kernel) k⟩
  have f6 : Converges (219+256*k) ↔ Converges (876+1024*k) :=
    ⟨shift_meet ⟨219,256⟩ 0 ⟨876,1024⟩ 2 (by decide +kernel) k,
     shift_meet ⟨876,1024⟩ 2 ⟨219,256⟩ 0 (by decide +kernel) k⟩
  exact f0.trans (f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6))))))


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


-- Keep the least nonnegative representative, including the quotient witness.
private theorem bounded (A D M r : Nat) (hr : r<M) (x q : Nat)
    (e : A+D*x=r+M*q) : ∃ k v, k<M ∧ A+D*k=r+M*v := by
  induction x using Nat.strongRecOn generalizing q with
  | ind x ih =>
    by_cases small : x<M
    · exact ⟨x,q,small,e⟩
    have big : D ≤ q := by
      apply Classical.byContradiction
      intro neg
      have u := Nat.mul_le_mul_left M (show q+1 ≤ D by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm M D] at u
      have := Nat.mul_le_mul_left D (show M ≤ x by omega)
      omega
    apply ih (x-M) (by omega) (q-D)
    have low := Nat.mul_le_mul_left M big
    have lowX := Nat.mul_le_mul_left D (show M ≤ x by omega)
    rw [Nat.mul_comm D M] at lowX
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm D M]
    omega

-- Divide the previous witness by four after adding 0,81,162 or 243.


def OddBase (l h s : Nat) : Prop :=
  1 ≤ l ∧ ∃ b u : Nat, b%2=1 ∧ 81*s=75+256*(4^l*b) ∧
    3^(l+1)*b+3=2^(h+1)*u ∧ (3^h*u)%4=3

theorem pair (q h u : Nat) (eq : q+1=2^h*u) (ok : (3^h*u)%4=3) :
    Converges (3*q+2) ↔ Converges q :=
  ⟨ReverseAdaptiveQ64.adaptive h q u eq (.inl ok),InputK17.adaptive h q u eq ok⟩

private theorem last (d h u : Nat) (od : d%2=1)
    (eq : 3*d+3=2^(h+1)*u) (ok : (3^h*u)%4=3) : E (1+2*d) := by
  rw [Nat.pow_succ',Nat.mul_assoc] at eq
  let k := d/2
  have dk : d=1+2*k := by unfold k; omega
  have p := pair (2+3*k) h u (by omega) ok
  rw [show 3*(2+3*k)+2=8+9*k by omega] at p
  have l : Converges (8+12*k) ↔ Converges (2+3*k) :=
    ⟨shift_meet ⟨8,12⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) k,
     shift_meet ⟨2,3⟩ 0 ⟨8,12⟩ 2 (by decide +kernel) k⟩
  have r : Converges (8+9*k) ↔ Converges (3+4*k) :=
    ⟨shift_meet ⟨8,9⟩ 0 ⟨3,4⟩ 2 (by decide +kernel) k,
     shift_meet ⟨3,4⟩ 2 ⟨8,9⟩ 0 (by decide +kernel) k⟩
  unfold E
  rw [show 1+2*d=3+4*k by omega,show 3*(3+4*k)-1=8+12*k by omega]
  exact l.trans (p.symm.trans r)

theorem shape {l h s : Nat} (g : OddBase l h s) : s%1024=987 := by
  obtain ⟨hl,b,u,_,e,_,_⟩ := g
  cases l with
  | zero => omega
  | succ i =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    omega

theorem terminal {l h s : Nat} (g : OddBase l h s) : Q s := by
  have hs := shape g
  obtain ⟨_,b,u,ob,e,f,ok⟩ := g
  rw [Nat.pow_succ',Nat.mul_assoc] at f
  have a := last (3^l*b) h u (oddmul (odd3 l) ob) f ok
  rw [show 2*(3^l*b)=3^l*(2*b) by ac_rfl] at a
  have r := normalize l (2*b) a
  rw [show 4^l*(2*b)=2*(4^l*b) by ac_rfl] at r
  obtain ⟨k,rfl⟩ : ∃ k, s=219+256*k := ⟨s/256,by omega⟩
  apply triple
  rwa [show 139+162*k=1+2*(4^l*b) by omega]

private theorem factor2 {B D : Nat} (hb : B%2=1) (hd : D%2=1)
    (h l : Nat) (eq : 2^h*B=2^l*D) : h=l ∧ B=D := by
  induction h generalizing l with
  | zero =>
    cases l with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq; exact ⟨rfl,eq⟩
    | succ l =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq
      omega
  | succ h ih =>
    cases l with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at eq
      omega
    | succ l =>
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 2 (2^l)] at eq
      obtain ⟨e,b⟩ := ih l (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq)
      exact ⟨congrArg Nat.succ e,b⟩

private theorem twice (l b : Nat) : 2^(2*l+1)*b=2*(4^l*b) := by
  rw [Nat.pow_succ',Nat.pow_mul,Nat.mul_assoc]
  

theorem noEdge {l h s j t : Nat} (g : OddBase l h s) (f : Edge j s t) : False := by
  obtain ⟨_,b,_,ob,e,_,_⟩ := g
  obtain ⟨c,oc,i,_⟩ := f.data
  have x := factor2 ob oc (2*l+1) (2*j) (by
    rw [twice,Nat.pow_mul]
    change 2*(4^l*b)=4^j*c
    omega)
  omega

theorem disjoint {l h s : Nat} {ls : List Nat} (g : OddBase l h s)
    (d : VariableK16.Derives ls s) : False := by
  cases d with
  | base => have := shape g; omega
  | next e _ => exact noEdge g e

private theorem oddU {h u : Nat} (ok : (3^h*u)%4=3) : u%2=1 := by
  have p : (3^h*u)%2=1 := by omega
  rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at p
  exact p

theorem unique {l h s j n : Nat} (g : OddBase l h s) (f : OddBase j n s) :
    l=j ∧ h=n := by
  obtain ⟨_,b,u,ob,e,x,a⟩ := g
  obtain ⟨_,c,v,oc,i,y,d⟩ := f
  obtain ⟨eq,rfl⟩ := factor2 ob oc (2*l+1) (2*j+1) (by rw [twice,twice]; omega)
  have lj : l=j := by omega
  subst j
  have z := factor2 (oddU a) (oddU d) (h+1) (n+1) (x.symm.trans y)
  omega

private theorem seed81 (l : Nat) :
    ∃ b y : Nat, b<81 ∧ 81*y=75+256*(4^l*b) := by
  induction l with
  | zero => exact ⟨69,219,by decide,by decide⟩
  | succ l ih =>
    obtain ⟨b,y,hb,hy⟩ := ih
    let j := (3*b)%4
    let c := (b+81*j)/4
    have ec : 4*c=b+81*j := by unfold c j; omega
    have hc : c<81 := by unfold c j; omega
    refine ⟨c,y+256*(4^l*j),hc,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc (4^l) 4 c,ec,Nat.mul_add (4^l) b,
        show 4^l*(81*j)=81*(4^l*j) by ac_rfl]
    omega


private theorem unit4 (h : Nat) : ∃ a : Nat, a<4 ∧ 3^h*a%4=3 := by
  have p := odd3 h
  by_cases e : 3^h%4=1
  · exact ⟨3,by decide,by omega⟩
  · exact ⟨1,by decide,by omega⟩

private theorem line {A D r m x v : Nat} (e : A+D*x=r+m*v) (s : Nat) :
    A+D*(x+m*s)=r+m*(v+D*s) := by
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add m v, Nat.add_assoc]
  congr 1
  ac_rfl

theorem crt (l h : Nat) (hl : 1 ≤ l) :
    ∃ r : Nat, r < 2^(11+2*l+h) ∧ ∀ w : Nat, OddBase l h (r+2^(11+2*l+h)*w) := by
  obtain ⟨b,y,hb,hy⟩ := seed81 l
  obtain ⟨a,ha,ga⟩ := unit4 h
  let T := 2^(h+1)
  let M := T*4
  let D := 3^(l+1)*81
  have hr : T*a<M := Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (by decide))
  obtain ⟨x,q,eq⟩ := solve (3^ (l+1)*b+3) D (T*a) (h+1+2)
    (oddmul (odd3 (l+1)) (by decide))
  rw [Nat.pow_add 2 (h+1) 2] at eq
  obtain ⟨k,v,hk,ev⟩ := bounded (3^(l+1)*b+3) D M (T*a) hr x q eq
  let B := b+81*k
  let S := y+256*(4^l*k)
  have eb : 81*S=75+256*(4^l*B) := by
    unfold S B
    rw [Nat.mul_add (4^l) b,show 4^l*(81*k)=81*(4^l*k) by ac_rfl]
    omega
  have sb : S < 256*(4^l*M) := by
    have bound : B+1 ≤ 81*M := by unfold B; omega
    have low := Nat.mul_le_mul_left (4^l) bound
    rw [Nat.mul_add,Nat.mul_one,show 4^l*(81*M)=81*(4^l*M) by ac_rfl] at low
    have pos : 0 < (4:Nat)^l := Nat.pow_pos (by decide)
    omega
  have period : 2^(11+2*l+h)=256*(4^l*M) := by
    unfold M T
    rw [show 11+2*l+h=8+(2*l+(h+1+2)) by omega,
        Nat.pow_add 2 8,Nat.pow_add 2 (2*l),Nat.pow_add 2 (h+1) 2,Nat.pow_mul]
  rw [period]
  refine ⟨S,sb,?_⟩
  intro w
  let j := k+M*w
  let c := b+81*j
  let z := v+D*w
  have ec : 3^(l+1)*c+3=T*(a+4*z) := by
    have f : 3^(l+1)*b+3+D*j=T*a+M*z := line ev w
    unfold c
    rw [Nat.mul_add (3^(l+1)) b,← Nat.mul_assoc (3^(l+1)) 81 j,
        Nat.mul_add T a,← Nat.mul_assoc T 4 z]
    unfold M D at f
    omega
  have oc : c%2=1 := by
    have p : 3^(l+1)*c%2=1 := by
      unfold T at ec
      rw [show (2:Nat)^(h+1)=2*2^h by rw [Nat.pow_succ'], Nat.mul_assoc 2 (2^h)] at ec
      omega
    rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at p
    exact p
  refine ⟨hl,c,a+4*z,oc,?_,ec,?_⟩
  · unfold c j
    rw [Nat.mul_add 81 k,← Nat.add_assoc b, Nat.mul_add (4^l) (b+81*k),
        show 4^l*(81*(M*w))=81*((4^l*M)*w) by ac_rfl, Nat.mul_assoc 256 (4^l*M) w]
    unfold B at eb
    omega
  · rw [Nat.mul_add,show 3^h*(4*z)=4*(3^h*z) by ac_rfl]
    omega

inductive Derives (l h : Nat) : List Nat → Nat → Prop where
  | base {s : Nat} (g : OddBase l h s) : Derives l h [] s
  | next {ls : List Nat} {j s t : Nat} (e : Edge j s t) (d : Derives l h ls t) :
      Derives l h (j::ls) s

theorem sound {l h s : Nat} {ls : List Nat} (d : Derives l h ls s) : Q s := by
  induction d with
  | base g => exact terminal g
  | next e _ ih => exact VariableK16.step e ih

theorem separateWords {l h s : Nat} {ls : List Nat} (d : Derives l h ls s) :
    ∀ {js : List Nat} {v : Nat}, VariableK16.Derives js v → s=v → False := by
  induction d with
  | base g =>
    intro js v f eq
    subst v
    exact disjoint g f
  | next e _ ih =>
    intro js v f eq
    cases f with
    | base => have := VariableK16.shape e; omega
    | next g q =>
      subst v
      exact ih q (VariableK16.deterministic e g).2

theorem uniqueWord {l h s : Nat} {ls : List Nat} (d : Derives l h ls s) :
    ∀ {j n v : Nat} {js : List Nat}, Derives j n js v → s=v → l=j ∧ h=n ∧ ls=js := by
  induction d with
  | base g =>
    intro j n v js f eq
    subst v
    cases f with
    | base a => exact ⟨(unique g a).1,(unique g a).2,rfl⟩
    | next e _ => exact (noEdge g e).elim
  | next e _ ih =>
    intro j n v js f eq
    subst v
    cases f with
    | base a => exact (noEdge a e).elim
    | next g q =>
      obtain ⟨rfl,rfl⟩ := VariableK16.deterministic e g
      obtain ⟨hl,hh,hw⟩ := ih q rfl
      exact ⟨hl,hh,congrArg (List.cons _) hw⟩

-- Reuse the private arithmetic lifting proof of VariableK16 verbatim.
private theorem evenSeed81 (l : Nat) :
    ∃ b y : Nat, b<81 ∧ 81*y=75+128*(4^l*b) := by
  induction l with
  | zero => exact ⟨57,91,by decide,by decide⟩
  | succ l ih =>
    obtain ⟨b,y,hb,hy⟩ := ih
    let j := (3*b)%4
    let c := (b+81*j)/4
    have ec : 4*c=b+81*j := by unfold c j; omega
    have hc : c<81 := by unfold c j; omega
    refine ⟨c,y+128*(4^l*j),hc,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc (4^l) 4 c,ec,Nat.mul_add (4^l) b,
        show 4^l*(81*j)=81*(4^l*j) by ac_rfl]
    omega

private theorem liftClass (l m r : Nat) (hl : 1 ≤ l) (hr : r<2^m) :
    ∃ s₀ : Nat, s₀ < 512*(4^l*2^m) ∧ ∀ w : Nat, ∃ z : Nat,
      Edge l (s₀+512*(4^l*2^m)*w) (r+2^m*z) := by
  obtain ⟨b,y,hb,hy⟩ := evenSeed81 l
  let P := 2^m
  have hp : r<P := hr
  obtain ⟨x,q,eq⟩ := solve (1+3^l*b) (3^l*81) (4*r) (2+m) (oddmul (odd3 l) (by decide))
  rw [Nat.pow_add] at eq
  obtain ⟨k,v,hk,ev⟩ := bounded (1+3^l*b) (3^l*81) (4*P) (4*r) (by omega) x q eq
  let B := b+81*k
  let S := y+128*(4^l*k)
  have eb : 81*S=75+128*(4^l*B) := by
    unfold S B
    rw [Nat.mul_add (4^l) b,show 4^l*(81*k)=81*(4^l*k) by ac_rfl]
    omega
  have et : 4*(r+P*v)=1+3^l*B := by
    unfold B
    rw [Nat.mul_add (3^l) b,← Nat.mul_assoc (3^l) 81 k]
    rw [Nat.mul_assoc 4 P v] at ev
    omega
  have sb : S < 512*(4^l*P) := by
    have bound : B+1 ≤ 324*P := by unfold B; omega
    have low := Nat.mul_le_mul_left (4^l) bound
    rw [Nat.mul_add,Nat.mul_one,show 4^l*(324*P)=324*(4^l*P) by ac_rfl] at low
    have pos : 0 < (4:Nat)^l := Nat.pow_pos (by decide)
    omega
  refine ⟨S,sb,?_⟩
  intro w
  let z := v+3^l*(81*w)
  let c := B+324*(P*w)
  have et' : 4*(r+P*z)=1+3^l*c := by
    unfold z c
    rw [Nat.mul_add P v,Nat.mul_add (3^l) B,
        show 3^l*(324*(P*w))=4*(P*(3^l*(81*w))) by
          rw [show (324:Nat)=4*81 by decide]
          ac_rfl]
    omega
  have odd : c%2=1 := by
    have h : (3^l*c)%2=1 := by omega
    rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at h
    exact h
  refine ⟨z,hl,c,odd,?_,et'⟩
  change 81*(S+512*(4^l*P)*w)=75+128*(4^l*c)
  unfold c
  rw [Nat.mul_add (4^l) B,
      show 4^l*(324*(P*w))=324*((4^l*P)*w) by ac_rfl,
      Nat.mul_assoc 512 (4^l*P) w]
  omega

def bits (l h : Nat) : List Nat → Nat
  | [] => 11+2*l+h
  | j::js => 9+2*j+bits l h js

def stride (l h : Nat) (ls : List Nat) := 2^(bits l h ls)

theorem progression (l h : Nat) (hl : 1 ≤ l) (ls : List Nat) (ok : ∀ j ∈ ls, 1 ≤ j) :
    ∃ r, r < stride l h ls ∧ ∀ w, Derives l h ls (r+stride l h ls*w) := by
  induction ls with
  | nil =>
    obtain ⟨r,hr,d⟩ := crt l h hl
    exact ⟨r,hr,fun w => Derives.base (d w)⟩
  | cons j js ih =>
    obtain ⟨r,hr,d⟩ := ih (fun i hi => ok i (List.mem_cons_of_mem j hi))
    obtain ⟨s,hs,e⟩ := liftClass j (bits l h js) r (ok j (by simp)) hr
    have p : stride l h (j::js)=512*(4^j*stride l h js) := by
      unfold stride
      rw [bits,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
    rw [p]
    refine ⟨s,hs,?_⟩
    intro w
    obtain ⟨z,hz⟩ := e w
    exact Derives.next hz (d z)

theorem allWords (l h : Nat) (hl : 1 ≤ l) (ls : List Nat) (ok : ∀ j ∈ ls, 1 ≤ j) :
    ∃ r, r < stride l h ls ∧ ∀ w, Q (r+stride l h ls*w) := by
  obtain ⟨r,hr,d⟩ := progression l h hl ls ok
  exact ⟨r,hr,fun w => sound (d w)⟩
end OddK16
