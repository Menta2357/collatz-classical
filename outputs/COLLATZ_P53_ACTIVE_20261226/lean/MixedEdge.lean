import OddK16
namespace MixedK16
open Phase85Unweighted CentralBridge RecursiveK16
open CollatzCharacterBridge.CoberturaInverted
open VariableK16 (Edge)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

-- Private physical helpers from OddK16.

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


theorem oddmul {x y : Nat} (hx : x%2=1) (hy : y%2=1) : x*y%2=1 := by
  rw [Nat.mul_mod,hx,hy]
theorem odd3 (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; exact oddmul ih (by decide)



def OddEdge (l h s t : Nat) : Prop :=
  1 ≤ l ∧ 2*h ≤ l ∧ ∃ b u : Nat, b%2=1 ∧ 81*s=75+256*(4^l*b) ∧
    3^(l+1)*b+3=2^(h+1)*u ∧ (3^h*u)%16=5 ∧ 16*t=3*(3^h*u)+1

def P (x : Nat) := Converges (3*x+2) ↔ Converges x

theorem normalizeP (h q u : Nat) (eq : q+1=2^h*u)
    (endP : P (3^h*u-1)) : P q := by
  induction h generalizing q u with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq endP
    rwa [show u-1=q by omega] at endP
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at eq endP
    rw [show 2^h*(2*u)=2*(2^h*u) by ac_rfl] at eq
    have d := ih (3*(q/2)+2) (3*u) (by
      rw [show 2^h*(3*u)=3*(2^h*u) by ac_rfl]; omega) endP
    let k := q/2
    have l : Converges (5+6*k) ↔ Converges (8+9*k) :=
      ⟨shift_meet ⟨5,6⟩ 1 ⟨8,9⟩ 0 (by decide +kernel) k,
       shift_meet ⟨8,9⟩ 0 ⟨5,6⟩ 1 (by decide +kernel) k⟩
    have r : Converges (2+3*k) ↔ Converges (1+2*k) :=
      ⟨shift_meet ⟨2,3⟩ 0 ⟨1,2⟩ 1 (by decide +kernel) k,
       shift_meet ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) k⟩
    unfold P at d ⊢
    rw [show 3*(3*(q/2)+2)+2=8+9*k by unfold k; omega,
        show 3*(q/2)+2=2+3*k by unfold k; omega] at d
    rw [show 5+6*k=3*q+2 by unfold k; omega] at l
    rw [show 1+2*k=q by unfold k; omega] at r
    exact l.trans (d.trans r)

theorem returnQ {z t : Nat} (hz : z%16=5) (eq : 16*t=3*z+1) (g : Q t) :
    P (z-1) := by
  let k := z/16
  have et : t=1+3*k := by unfold k; omega
  have ez : z=5+16*k := by unfold k; omega
  unfold Q E at g
  rw [show 3*(4*t)-1=11+36*k by omega,show 4*t=4+12*k by omega] at g
  have l : Converges (14+48*k) ↔ Converges (11+36*k) :=
    ⟨shift_meet ⟨14,48⟩ 4 ⟨11,36⟩ 2 (by decide +kernel) k,
     shift_meet ⟨11,36⟩ 2 ⟨14,48⟩ 4 (by decide +kernel) k⟩
  have r : Converges (4+12*k) ↔ Converges (4+16*k) :=
    ⟨shift_meet ⟨4,12⟩ 2 ⟨4,16⟩ 4 (by decide +kernel) k,
     shift_meet ⟨4,16⟩ 4 ⟨4,12⟩ 2 (by decide +kernel) k⟩
  unfold P
  rw [show 3*(z-1)+2=14+48*k by omega,show z-1=4+16*k by omega]
  exact l.trans (g.trans r)

private theorem last (d h u : Nat) (od : d%2=1)
    (eq : 3*d+3=2^(h+1)*u) (ok : P (3^h*u-1)) : E (1+2*d) := by
  rw [Nat.pow_succ',Nat.mul_assoc] at eq
  let k := d/2
  have dk : d=1+2*k := by unfold k; omega
  have p := normalizeP h (2+3*k) u (by omega) ok
  unfold P at p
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

theorem shape {l h s t : Nat} (g : OddEdge l h s t) : s%1024=987 := by
  obtain ⟨hl,_,b,u,_,e,_,_⟩ := g
  cases l with
  | zero => omega
  | succ i =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    omega

theorem oddStep {l h s t : Nat} (g : OddEdge l h s t) (prev : Q t) : Q s := by
  have hs := shape g
  obtain ⟨_,_,b,u,ob,e,f,hz,et⟩ := g
  rw [Nat.pow_succ',Nat.mul_assoc] at f
  have a := last (3^l*b) h u (oddmul (odd3 l) ob) f (returnQ hz et prev)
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
  

theorem noEven {l h s v j t : Nat} (g : OddEdge l h s v) (f : Edge j s t) : False := by
  obtain ⟨_,_,b,_,ob,e,_,_⟩ := g
  obtain ⟨c,oc,i,_⟩ := f.data
  have x := factor2 ob oc (2*l+1) (2*j) (by
    rw [twice,Nat.pow_mul]
    change 2*(4^l*b)=4^j*c
    omega)
  omega


private theorem oddUnit {h u : Nat} (ok : (3^h*u)%4=1 ∨ (3^h*u)%4=3) : u%2=1 := by
  have p : (3^h*u)%2=1 := by omega
  rw [Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at p
  exact p

theorem noTerminal {l h s t j n : Nat} (g : OddEdge l h s t) (f : OddK16.OddBase j n s) : False := by
  obtain ⟨_,_,b,u,ob,e,x,a,_⟩ := g
  obtain ⟨_,c,v,oc,i,y,d⟩ := f
  obtain ⟨eq,rfl⟩ := factor2 ob oc (2*l+1) (2*j+1) (by rw [twice,twice]; omega)
  have lj : l=j := by omega
  subst j
  obtain ⟨eh,rfl⟩ := factor2 (oddUnit (h:=h) (u:=u) (by omega)) (oddUnit (.inr d))
    (h+1) (n+1) (x.symm.trans y)
  have hn : h=n := by omega
  subst n
  omega

theorem oddUnique {l h s t j n w : Nat} (g : OddEdge l h s t) (f : OddEdge j n s w) :
    l=j ∧ h=n ∧ t=w := by
  obtain ⟨_,_,b,u,ob,e,x,a,et⟩ := g
  obtain ⟨_,_,c,v,oc,i,y,d,ew⟩ := f
  obtain ⟨eq,rfl⟩ := factor2 ob oc (2*l+1) (2*j+1) (by rw [twice,twice]; omega)
  have lj : l=j := by omega
  subst j
  obtain ⟨eh,rfl⟩ := factor2 (oddUnit (h:=h) (u:=u) (by omega)) (oddUnit (h:=n) (u:=v) (by omega))
    (h+1) (n+1) (x.symm.trans y)
  have hn : h=n := by omega
  subst n
  exact ⟨rfl,rfl,by omega⟩

private theorem scale (l h : Nat) (hl : 2*h ≤ l) : 3^h*3^l ≤ 2^h*4^l := by
  obtain ⟨k,rfl⟩ : ∃ k, l=2*h+k := ⟨l-2*h,by omega⟩
  rw [Nat.pow_add 3 (2*h),Nat.pow_add 4 (2*h),← Nat.mul_assoc,← Nat.mul_assoc]
  clear hl
  apply Nat.mul_le_mul
  · induction h with
    | zero => decide
    | succ i ih =>
      rw [show 2*(i+1)=2*i+2 by omega,Nat.pow_add 3 (2*i),Nat.pow_add 4 (2*i),
          Nat.pow_succ 3 i,Nat.pow_succ 2 i,
          show 3^i*3*(3^(2*i)*3^2)=27*(3^i*3^(2*i)) by
            rw [show (27:Nat)=3*3^2 by decide]; ac_rfl,
          show 2^i*2*(4^(2*i)*4^2)=32*(2^i*4^(2*i)) by
            rw [show (32:Nat)=2*4^2 by decide]; ac_rfl]
      omega
  · induction k with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ,Nat.pow_succ]; omega

theorem descent {l h s t : Nat} (g : OddEdge l h s t) : 0<t ∧ t<s := by
  obtain ⟨_,hl,b,u,ob,e,x,_,et⟩ := g
  have sm := Nat.mul_le_mul_right b (scale l h hl)
  rw [Nat.mul_assoc,Nat.mul_assoc (2^h)] at sm
  have lo : 3^h ≤ 3^h*(3^l*b) := by
    have a := Nat.mul_le_mul_left (3^h) (show 1 ≤ 3^l*b from
      Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
    rwa [Nat.mul_one] at a
  have ht := congrArg (fun y : Nat => 3^h*y) x
  dsimp only at ht
  rw [Nat.pow_succ',Nat.mul_assoc 3 (3^l),Nat.mul_add,
      show 3^h*(3*(3^l*b))=3*(3^h*(3^l*b)) by ac_rfl,
      show (2:Nat)^(h+1)=2*2^h by rw [Nat.pow_succ']] at ht
  have hd : 3^h*(2*2^h*u)=2*(2^h*(3^h*u)) := by ac_rfl
  rw [hd] at ht
  have tt := congrArg (fun y : Nat => 2^h*y) et
  dsimp only at tt
  rw [Nat.mul_add, Nat.mul_one,show 2^h*(16*t)=16*(2^h*t) by ac_rfl,
      show 2^h*(3*(3^h*u))=3*(2^h*(3^h*u)) by ac_rfl] at tt
  have se := congrArg (fun y : Nat => 2^h*y) e
  dsimp only at se
  rw [Nat.mul_add,show 2^h*(81*s)=81*(2^h*s) by ac_rfl,
      show 2^h*(256*(4^l*b))=256*(2^h*(4^l*b)) by ac_rfl] at se
  have pos : 0<2^h := Nat.pow_pos (by decide)
  have lt : 2^h*t < 2^h*s := by omega
  constructor
  · omega
  · by_cases z : t<s
    · exact z
    · have := Nat.mul_le_mul_left (2^h) (show s≤t by omega)
      omega

end MixedK16
