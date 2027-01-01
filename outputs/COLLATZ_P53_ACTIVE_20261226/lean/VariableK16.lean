import RecursiveK16

namespace VariableK16
open Phase85Unweighted CentralBridge RecursiveK16
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

structure Edge (l s t : Nat) : Prop where
  pos : 1 ≤ l
  data : ∃ b : Nat, b%2=1 ∧ 81*s=75+128*(4^l*b) ∧ 4*t=1+3^l*b

theorem descent {l s t : Nat} (e : Edge l s t) : 0<t ∧ t<s := by
  obtain ⟨b,_,h,g⟩ := e.data
  have p : 3^l ≤ (4:Nat)^l := by
    clear h g e
    induction l with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
  have := Nat.mul_le_mul_right b p
  omega

theorem shape {l s t : Nat} (e : Edge l s t) : s%512=475 := by
  obtain ⟨b,_,h,_⟩ := e.data
  have hl := e.pos
  cases l with
  | zero => omega
  | succ i =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    omega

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

theorem step {l s t : Nat} (e : Edge l s t) (prev : Q t) : Q s := by
  have hs := shape e
  obtain ⟨b,_,eq,g⟩ := e.data
  unfold Q at prev
  rw [g] at prev
  have r := normalize l b prev
  have ex : ∃ k, s=219+256*k := ⟨s/256,by omega⟩
  obtain ⟨k,rfl⟩ := ex
  apply triple
  rwa [show 139+162*k=1+4^l*b by omega]

inductive Derives : List Nat → Nat → Prop where
  | base (w : Nat) : Derives [] (1243+2048*w)
  | next {ls : List Nat} {l s t : Nat} (e : Edge l s t) (d : Derives ls t) :
      Derives (l::ls) s

theorem sound {ls : List Nat} {s : Nat} (d : Derives ls s) : Q s := by
  induction d with
  | base w => exact RecursiveK16.base w
  | next e _ ih => exact step e ih

private theorem factor {B D : Nat} (hb : B%2=1) (hd : D%2=1)
    (h l : Nat) (eq : 4^h*B=4^l*D) : h=l ∧ B=D := by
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
      rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 4 (4^l)] at eq
      obtain ⟨e,b⟩ := ih l (Nat.eq_of_mul_eq_mul_left (by decide : 0<4) eq)
      exact ⟨congrArg Nat.succ e,b⟩


theorem deterministic {l s t j u : Nat} (e : Edge l s t) (f : Edge j s u) :
    l=j ∧ t=u := by
  obtain ⟨b,ob,h,g⟩ := e.data
  obtain ⟨c,oc,i,k⟩ := f.data
  obtain ⟨rfl,rfl⟩ := factor ob oc l j (by omega)
  exact ⟨rfl,by omega⟩

theorem uniqueWord {ls : List Nat} {s : Nat} (d : Derives ls s) :
    ∀ {js : List Nat} {v : Nat}, Derives js v → s=v → ls=js := by
  induction d with
  | base w =>
    intro js v f eq
    cases f with
    | base => rfl
    | next e _ => have := shape e; omega
  | next e _ ih =>
    intro js v f eq
    cases f with
    | base => have := shape e; omega
    | next g q =>
      subst v
      obtain ⟨rfl,rfl⟩ := deterministic e g
      exact congrArg (List.cons _) (ih q rfl)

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
private theorem seed81 (l : Nat) :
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

def bits : List Nat → Nat
  | [] => 11
  | l::ls => 9+2*l+bits ls

def stride (ls : List Nat) := 2^(bits ls)

theorem stride_cons (l : Nat) (ls : List Nat) :
    stride (l::ls)=512*(4^l*stride ls) := by
  unfold stride
  rw [bits,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]

private theorem liftClass (l m r : Nat) (hl : 1 ≤ l) (hr : r<2^m) :
    ∃ s₀ : Nat, s₀ < 512*(4^l*2^m) ∧ ∀ w : Nat, ∃ z : Nat,
      Edge l (s₀+512*(4^l*2^m)*w) (r+2^m*z) := by
  obtain ⟨b,y,hb,hy⟩ := seed81 l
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

theorem progression (ls : List Nat) (ok : ∀ l ∈ ls, 1 ≤ l) :
    ∃ r : Nat, r < stride ls ∧ ∀ w : Nat, Derives ls (r+stride ls*w) := by
  induction ls with
  | nil => exact ⟨1243,by decide,Derives.base⟩
  | cons l ls ih =>
    obtain ⟨r,hr,d⟩ := ih (fun i hi => ok i (List.mem_cons_of_mem l hi))
    obtain ⟨s,hs,e⟩ := liftClass l (bits ls) r (ok l (by simp)) hr
    rw [stride_cons]
    refine ⟨s,hs,?_⟩
    intro w
    obtain ⟨z,hz⟩ := e w
    exact Derives.next hz (d z)

theorem allWords (ls : List Nat) (ok : ∀ l ∈ ls, 1 ≤ l) :
    ∃ r : Nat, r < stride ls ∧ ∀ w : Nat, Q (r+stride ls*w) := by
  obtain ⟨r,hr,d⟩ := progression ls ok
  exact ⟨r,hr,fun w => sound (d w)⟩
end VariableK16
