import MixedEdge
namespace MixedK16
open VariableK16 (Edge)
open RecursiveK16 (Q)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

private theorem strip (A k x y : Nat) (odd : A%2=1) (e : A*x=2^k*y) :
    ∃ u : Nat, x=2^k*u ∧ y=A*u := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at e ⊢
    exact ⟨x,rfl,e.symm⟩
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    have xo : x%2=0 := by
      have g : A*x%2=0 := by omega
      rw [Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod] at g
      exact g
    have ex : A*(x/2)=2^k*y := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      rw [show 2*(A*(x/2))=A*(2*(x/2)) by ac_rfl,show 2*(x/2)=x by omega,e]
    obtain ⟨u,hx,hy⟩ := ih (x/2) ex
    exact ⟨u,by rw [Nat.pow_succ',Nat.mul_assoc]; omega,hy⟩

theorem decode {l h s t b : Nat} (hl : 1 ≤ l) (lim : 2*h ≤ l)
    (es : 81*s=75+256*(4^l*b))
    (eq : 3^(h+1)*(3^(l+1)*b+3)+2^(h+1)=2^(h+1)*(16*t)) :
    OddEdge l h s t := by
  have pos : 0<2^(h+1) := Nat.pow_pos (by decide)
  have ht : 0<t := by
    cases t with
    | zero => rw [Nat.mul_zero] at eq; omega
    | succ => omega
  have sub : 3^(h+1)*(3^(l+1)*b+3)=2^(h+1)*(16*t-1) := by
    rw [Nat.mul_sub,Nat.mul_one]; omega
  obtain ⟨u,ex,ey⟩ := strip _ _ _ _ (odd3 (h+1)) sub
  rw [Nat.pow_succ',Nat.mul_assoc] at ey
  have ob : b%2=1 := by
    have ee : 3^(l+1)*b%2=1 := by
      rw [show (2:Nat)^(h+1)=2*2^h by rw [Nat.pow_succ'],Nat.mul_assoc 2 (2^h)] at ex
      omega
    rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at ee
    exact ee
  exact ⟨hl,lim,b,u,ob,es,ex,by omega,by omega⟩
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


private theorem line {A D r m x v : Nat} (e : A+D*x=r+m*v) (s : Nat) :
    A+D*(x+m*s)=r+m*(v+D*s) := by
  rw [Nat.mul_add,← Nat.add_assoc,e,Nat.mul_add m v, Nat.add_assoc]
  congr 1
  ac_rfl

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

theorem oddClass (l h m r : Nat) (hl : 1 ≤ l) (lim : 2*h ≤ l) (hr : r<2^m) :
    ∃ S : Nat, S < 2^(13+2*l+h+m) ∧ ∀ w : Nat, ∃ z : Nat,
      OddEdge l h (S+2^(13+2*l+h+m)*w) (r+2^m*z) := by
  obtain ⟨b,y,hb,hy⟩ := seed81 l
  let T := 2^(h+1)*16
  let M := T*2^m
  let D := 3^(h+1)*(3^(l+1)*81)
  let A := 3^(h+1)*(3^(l+1)*b+3)+2^(h+1)
  have ht : 0<T := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have em : 2^(h+1+4+m)=M := by
    unfold M T
    rw [Nat.pow_add 2 (h+1+4),Nat.pow_add 2 (h+1)]
  obtain ⟨x,q,eq⟩ := solve A D (T*r) (h+1+4+m)
    (oddmul (odd3 _) (oddmul (odd3 _) (by decide)))
  rw [em] at eq
  obtain ⟨k,v,hk,ev⟩ := bounded A D M (T*r) (Nat.mul_lt_mul_of_pos_left hr ht) x q eq
  let B := b+81*k
  let S := y+256*(4^l*k)
  have eb : 81*S=75+256*(4^l*B) := by
    unfold S B
    rw [Nat.mul_add (4^l) b,show 4^l*(81*k)=81*(4^l*k) by ac_rfl]
    omega
  have sb : S < 256*(4^l*M) := by
    have low := Nat.mul_le_mul_left (4^l) (show B+1 ≤ 81*M by unfold B; omega)
    rw [Nat.mul_add,Nat.mul_one,show 4^l*(81*M)=81*(4^l*M) by ac_rfl] at low
    have pos : 0 < (4:Nat)^l := Nat.pow_pos (by decide)
    omega
  have period : 2^(13+2*l+h+m)=256*(4^l*M) := by
    rw [show 13+2*l+h+m=8+(2*l+(h+1+4+m)) by omega,
        Nat.pow_add 2 8,Nat.pow_add 2 (2*l),Nat.pow_mul,em]
  rw [period]
  refine ⟨S,sb,?_⟩
  intro w
  let j := k+M*w
  let z := v+D*w
  refine ⟨z,decode (b:=b+81*j) hl lim ?_ ?_⟩
  · unfold j
    rw [Nat.mul_add 81 k,← Nat.add_assoc b, Nat.mul_add (4^l) (b+81*k),
        show 4^l*(81*(M*w))=81*((4^l*M)*w) by ac_rfl, Nat.mul_assoc 256 (4^l*M) w]
    unfold B at eb
    omega
  · have f : A+D*j=T*r+M*z := line ev w
    have lhs : 3^(h+1)*(3^(l+1)*(b+81*j)+3)+2^(h+1)=A+D*j := by
      unfold A D
      rw [Nat.mul_add (3^(l+1)) b, Nat.add_right_comm _ _ 3,
          Nat.mul_add (3^(h+1)) (3^(l+1)*b+3),
          Nat.mul_assoc (3^(h+1)) (3^(l+1)*81) j, Nat.mul_assoc (3^(l+1)) 81 j]
      omega
    rw [lhs,f,← Nat.mul_assoc (2^(h+1)) 16]
    change T*r+T*2^m*z=T*(r+2^m*z)
    rw [Nat.mul_add T r,← Nat.mul_assoc T (2^m)]

inductive Move where
  | even (l : Nat) (pos : 1 ≤ l)
  | odd (l h : Nat) (pos : 1 ≤ l) (lim : 2*h ≤ l)

inductive Base where
  | old
  | direct (l h : Nat) (pos : 1 ≤ l)

def Moves : Move → Nat → Nat → Prop
  | .even l _, s,t => Edge l s t
  | .odd l h _ _, s,t => OddEdge l h s t

def Ends : Base → Nat → Prop
  | .old, s => ∃ w, s=1243+2048*w
  | .direct l h _, s => OddK16.OddBase l h s

def cost : Move → Nat
  | .even l _ => 9+2*l
  | .odd l h _ _ => 13+2*l+h

def lengthBits (b : Base) : List Move → Nat
  | [] => match b with
    | .old => 11
    | .direct l h _ => 11+2*l+h
  | i::xs => cost i + lengthBits b xs

def stride (b : Base) (xs : List Move) := 2^(lengthBits b xs)

inductive Derives (b : Base) : List Move → Nat → Prop where
  | stop {s : Nat} (e : Ends b s) : Derives b [] s
  | next {s t : Nat} {i : Move} {xs : List Move} (e : Moves i s t) (d : Derives b xs t) :
      Derives b (i::xs) s

theorem decreases {i : Move} {s t : Nat} (e : Moves i s t) : 0<t ∧ t<s := by
  cases i with
  | even => exact VariableK16.descent e
  | odd => exact descent e

theorem sound {b : Base} {xs : List Move} {s : Nat} (d : Derives b xs s) : Q s := by
  induction d with
  | stop e =>
    cases b with
    | old =>
      obtain ⟨w,rfl⟩ := e
      exact RecursiveK16.base w
    | direct => exact OddK16.terminal e
  | @next s t i xs e _ ih =>
    cases i with
    | even => exact VariableK16.step e ih
    | odd => exact oddStep e ih

theorem oneMove {i j : Move} {s t u : Nat} (e : Moves i s t) (f : Moves j s u) :
    i=j ∧ t=u := by
  cases i <;> cases j
  · obtain ⟨rfl,rfl⟩ := VariableK16.deterministic e f
    exact ⟨rfl,rfl⟩
  · exact (noEven f e).elim
  · exact (noEven e f).elim
  · obtain ⟨rfl,rfl,rfl⟩ := oddUnique e f
    exact ⟨rfl,rfl⟩

theorem oneBase {b c : Base} {s : Nat} (e : Ends b s) (f : Ends c s) : b=c := by
  cases b <;> cases c
  · rfl
  · obtain ⟨w,rfl⟩ := e
    exact (OddK16.disjoint f (VariableK16.Derives.base w)).elim
  · obtain ⟨w,rfl⟩ := f
    exact (OddK16.disjoint e (VariableK16.Derives.base w)).elim
  · obtain ⟨rfl,rfl⟩ := OddK16.unique e f
    rfl

theorem noContinue {b : Base} {i : Move} {s t : Nat} (g : Ends b s) (e : Moves i s t) : False := by
  cases b with
  | old =>
    obtain ⟨w,rfl⟩ := g
    cases i with
    | even => have := VariableK16.shape e; omega
    | odd => have := shape e; omega
  | direct =>
    cases i with
    | even => exact OddK16.noEdge g e
    | odd => exact noTerminal e g

theorem uniqueWord {b : Base} {xs : List Move} {s : Nat} (d : Derives b xs s) :
    ∀ {c : Base} {ys : List Move} {v : Nat}, Derives c ys v → s=v → b=c ∧ xs=ys := by
  induction d with
  | stop g =>
    intro c ys v f eq
    subst v
    cases f with
    | stop e => exact ⟨oneBase g e,rfl⟩
    | next e _ => exact (noContinue g e).elim
  | next e _ ih =>
    intro c ys v f eq
    subst v
    cases f with
    | stop g => exact (noContinue g e).elim
    | next g q =>
      obtain ⟨rfl,rfl⟩ := oneMove e g
      obtain ⟨bc,xy⟩ := ih q rfl
      exact ⟨bc,congrArg (List.cons _) xy⟩

theorem liftMove (i : Move) (m r : Nat) (hr : r<2^m) :
    ∃ S : Nat, S < 2^(cost i+m) ∧ ∀ w : Nat, ∃ z : Nat,
      Moves i (S+2^(cost i+m)*w) (r+2^m*z) := by
  cases i with
  | odd l h hl lim => exact oddClass l h m r hl lim hr
  | even l hl =>
    rw [cost,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
    exact liftClass l m r hl hr

theorem progression (b : Base) (xs : List Move) :
    ∃ r : Nat, r < stride b xs ∧ ∀ w : Nat, Derives b xs (r+stride b xs*w) := by
  induction xs with
  | nil =>
    cases b with
    | old => exact ⟨1243,by decide,fun w => Derives.stop ⟨w,rfl⟩⟩
    | direct l h hl =>
      obtain ⟨r,hr,d⟩ := OddK16.crt l h hl
      exact ⟨r,hr,fun w => Derives.stop (d w)⟩
  | cons i xs ih =>
    obtain ⟨r,hr,d⟩ := ih
    obtain ⟨S,hs,e⟩ := liftMove i (lengthBits b xs) r hr
    refine ⟨S,hs,?_⟩
    intro w
    obtain ⟨z,hz⟩ := e w
    exact Derives.next hz (d z)

theorem allWords (b : Base) (xs : List Move) :
    ∃ r : Nat, r < stride b xs ∧ ∀ w : Nat, Q (r+stride b xs*w) := by
  obtain ⟨r,hr,d⟩ := progression b xs
  exact ⟨r,hr,fun w => sound (d w)⟩
end MixedK16
