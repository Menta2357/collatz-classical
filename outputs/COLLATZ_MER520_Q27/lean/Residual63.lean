import Clock63
import K2Mer276

namespace Mer273.Rest
open TerrasClock (orbit orbit_add)
open CollatzCharacterBridge.CoberturaInverted (X Y Transfer Converges converges_shift)
open CentralBridge (LiveNow)
open Height267 (Exact)
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

private theorem lifting : Lift := Power261.liftOrbit

/-- El único parámetro que se selecciona es el de la progresión original. -/
def start (x k : Nat) := Height267.root (q0-x) (3^292) k
def atStep (x k s : Nat) := start x k+2^k*s

theorem startLt (x k : Nat) : start x k<2^k :=
  (Height267.rootSpec (q0-x) (3^292) (by decide +kernel) k).1

private theorem phaseQ (t : Nat) : (q t)%64=phase t := by
  unfold q phase
  rw [Nat.add_mod,Nat.mul_mod,show q0%64=31 by decide +kernel,
      show 3^292%64=17 by decide +kernel]
  exact (show (31+17*t)%64=(31+17*(t%64)%64)%64 from
    (Nat.add_mod 31 (17*t) 64).trans
      (congrArg (fun z : Nat => (31%64+z)%64) (Nat.mul_mod 17 t 64))).symm

theorem realize {x k r : Nat} (hx : x<2^25) (lo : 6≤k)
    (hr : r<64) (ph : x%64=phase r) (s : Nat) :
    atStep x k s%64=r ∧ ∃ v, 0<v ∧ q (atStep x k s)=x+2^k*v := by
  have large : x<q0 := Nat.lt_trans hx (by decide +kernel)
  obtain ⟨z,eq⟩ := (Height267.rootSpec (q0-x) (3^292) (by decide +kernel) k).2
  change q0-x+3^292*start x k=2^k*z at eq
  have vz : 0<z := by
    by_cases h : z=0
    · rw [h,Nat.mul_zero] at eq
      have l := Nat.sub_pos_of_lt large
      exact False.elim (Nat.ne_of_gt (Nat.add_pos_left l _) eq)
    · exact Nat.pos_of_ne_zero h
  have base : q0+3^292*start x k=x+2^k*z := by
    rw [←eq,←Nat.add_assoc,Nat.add_sub_of_le large.le]
  let v := z+3^292*s
  have form : q (atStep x k s)=x+2^k*v := by
    unfold q atStep v
    rw [Nat.mul_add (3^292),←Nat.add_assoc,base,Nat.mul_left_comm (3^292) (2^k),
        Nat.mul_add (2^k),Nat.add_assoc]
  refine ⟨?_,v,Nat.add_pos_left vz _,form⟩
  have mod : phase (atStep x k s)=phase r := by
    obtain ⟨u,eu⟩ : 64 ∣ 2^k := Nat.pow_dvd_pow 2 lo
    rw [←phaseQ,form,eu,Nat.mul_assoc,Nat.add_mul_mod_self_left,ph]
  have cong : Nat.ModEq 64 (31+17*atStep x k s) (31+17*r) := mod
  have inv : Nat.ModEq 64 (atStep x k s) r :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 64 17)
      (Nat.ModEq.add_left_cancel' 31 cong)
  exact (show atStep x k s%64=r%64 from inv).trans (Nat.mod_eq_of_lt hr)

private theorem height {t x e k v : Nat} (r : x%2^(e+1)=2^e)
    (le : e+1≤k) (form : q t=x+2^k*v) :
    Exact (399+e) (9*I (high t)+7) := by
  obtain ⟨z,hz⟩ := Nat.pow_dvd_pow 2 le
  have eq : q t%2^(e+1)=2^e := by
    rw [form,hz,Nat.mul_assoc,Nat.add_mul_mod_self_left,r]
  rw [Height267.exactMod,highBook,Nat.add_assoc 399 e 1,
      Nat.pow_add 2 399 (e+1),Nat.mul_mod_mul_left,eq,Nat.pow_add]

private theorem injI {k l : Nat} (eq : I k=I l) : k=l := by
  have E := (Height267.book k).symm.trans
    ((congrArg (fun x : Nat => 9*x+7) eq).trans (Height267.book l))
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<3^292)
    (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<2^180) E))

/-- La guarda antigua observaría precisamente el reloj e+1 tras el corte. -/
theorem guardClock {t e : Nat} (ex : Exact (399+e) (9*I (high t)+7))
    (g : K2Mer276.G (high t)) : ∃ m, orbit (F (q t)) (e+1)=2^m := by
  obtain ⟨h,s,m,gt,eq,g⟩ := g
  have ht : Exact h (9*I (high t)+7) := by
    rw [eq]
    exact Height267.exactHeight (Nat.le_of_lt gt) s
  have same := Height267.exactUnique ht ex
  have base : orbit (X (J (Height267.R h s))) (286+(344+Height267.b h))=2^m := by
    change orbit (X (Pivot259.j (Height267.n h s))) _=_
    rw [orbit_add,Pivot259.xHit,Height267.cut]
    exact Eq.symm g
  have clock : 286+(344+Height267.b h)=849+(e+1) := by
    unfold Height267.b
    omega
  rw [←eq,clock,orbit_add _ 849,(highHit t).2] at base
  exact ⟨m,base⟩

def Fresh (t : Nat) : Prop :=
  (LiveNow (I (high t)) ∧ ¬K2Mer276.Updated (I (high t))) ∧
  (LiveNow (J (high t)) ∧ ¬K2Mer276.Updated (J (high t))) ∧
  P53Balance.NewDown (I (high t)) (J (high t))

theorem fresh {t e : Nat} (res : t%64≠31) (ex : Exact (399+e) (9*I (high t)+7))
    (stop : ∀ m, orbit (F (q t)) (e+1)≠2^m) : Fresh t := by
  have gt : 180<399+e := by omega
  have prior : LiveNow (I (high t)) ∧ ¬K2Mer262.Updated (I (high t)) := by
    have name := congrArg I (asHeight gt _ ex)
    rw [name]
    exact (Mer271.outside gt _).1
  refine ⟨⟨prior.1,?_⟩,K2Mer276.retained _,K2Mer276.down _⟩
  rintro (old | ⟨k,eligible,eq⟩)
  · exact prior.2 old
  have he := injI eq
  subst k
  rcases eligible with g | ⟨s,h⟩ | ⟨s,p,h⟩
  · obtain ⟨m,hit⟩ := guardClock ex g
    exact stop m hit
  · have E := lowHeight s
    rw [←h] at E
    have l := Height267.exactUnique E ex
    omega
  · unfold high at h
    have l := Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<2^219) (Nat.add_left_cancel h)
    exact res (l.symm ▸ p)

theorem pay {t n : Nat} (hit : orbit (q t) n=orbit (F (q t)) n)
    (source : Transfer (J (high t))) : Transfer (I (high t)) := by
  intro hx
  have u := (converges_shift (X (I (high t))) (399+n)).mpr hx
  rw [orbit_add,(highHit t).1,hit] at u
  have cx : Converges (X (J (high t))) := by
    apply (converges_shift _ (849+n)).mp
    rw [orbit_add,(highHit t).2]
    exact u
  have cy := (converges_shift (Y (J (high t))) 450).mpr (source cx)
  rw [yContact] at cy
  exact cy

/-- Hoja reutilizable. La exclusión de G se comprueba al reloj de la guarda. -/
theorem leaf {t x k e n v : Nat} (res : t%64≠31) (form : q t=x+2^k*v) (pos : 0<v)
    (ve : x%2^(e+1)=2^e) (ge : e+1≤k) (le : n≤k)
    (base : orbit x n=orbit (F x) n)
    (gap : TerrasClock.oddCount x n=TerrasClock.oddCount (F x) n+2)
    (rem : orbit (F x) (e+1)%2^(k-(e+1))≠0) :
    Fresh t ∧ orbit (X (I (high t))) (399+n)=orbit (X (J (high t))) (849+n) ∧
    (Transfer (J (high t)) → Transfer (I (high t))) := by
  have hit : orbit (q t) n=orbit (F (q t)) n := by
    rw [form]
    exact meet lifting le base gap v
  refine ⟨fresh res (height ve ge form) ?_,?_,pay hit⟩
  · rw [form]
    exact nonPower lifting ge rem pos
  · rw [orbit_add _ 399,orbit_add _ 849,(highHit t).1,(highHit t).2]
    exact hit

def win (r s : Nat) := atStep (row r).good (row r).k s
def delay (r d s : Nat) := atStep (row r).bad (24+d) s

/-- Al menos un cilindro de éxito en cada una de las 63 clases. -/
theorem success {r : Nat} (hr : r<64) (ne : r≠31) (s : Nat) :
    let t := win r s
    let n := (row r).n
    t%64=r ∧ n≤(row r).k ∧ (row r).k≤25 ∧ Fresh t ∧
    orbit (X (I (high t))) (399+n)=orbit (X (J (high t))) (849+n) ∧
    (Transfer (J (high t)) → Transfer (I (high t))) := by
  have data := spec hr ne
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at data
  obtain ⟨_,_,_,_,_,lt,ge,ve,ph,lo,hi,le,base,gap,rem⟩ := data
  have small := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0<2) hi)
  obtain ⟨p,v,pos,form⟩ := realize small lo hr ph s
  change win r s%64=r at p
  change q (win r s)=_ at form
  exact ⟨p,le,hi,leaf (fun h => ne (p.symm.trans h)) form pos ve ge le base gap rem⟩

/-- Todo el cilindro evita contacto, retorno no trivial y potencia durante d pasos. -/
theorem obstruct {r : Nat} (hr : r<64) (ne : r≠31) (d s : Nat) (hd : 8≤d) :
    let t := delay r d s
    t%64=r ∧ Fresh t ∧ Blocked d (q t) := by
  have data := spec hr ne
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at data
  obtain ⟨okx,lt,be,ve,ph,_⟩ := data
  have small := Nat.lt_trans lt (by decide : (2:Nat)^24<2^25)
  obtain ⟨p,v,pos,form⟩ := realize (k:=24+d) small (by omega) hr ph s
  change delay r d s%64=r at p
  change q (delay r d s)=_ at form
  have b : Blocked d (q (delay r d s)) := by
    rw [form]
    exact block lifting okx d v pos
  refine ⟨p,?_,b⟩
  exact fresh (p.symm ▸ ne) (height ve (by omega) form)
    (b 0 ((row r).be+1) (Nat.zero_le _) (Nat.le_trans be hd)).2.2

def Early (t D : Nat) : Prop :=
  ∃ i j : Nat, i≤D ∧ j≤D ∧ orbit (X (I (high t))) i=orbit (X (J (high t))) j

theorem original {t D : Nat} (b : Blocked (D+450) (q t)) : ¬ Early t D := by
  rintro ⟨i,j,hi,hj,eq⟩
  have h := congrArg (fun z => orbit z 849) eq
  change orbit (orbit _ i) 849=orbit (orbit _ j) 849 at h
  rw [←orbit_add,←orbit_add,show i+849=399+(i+450) by omega,Nat.add_comm j 849,
      orbit_add _ 399,orbit_add _ 849,(highHit t).1,(highHit t).2] at h
  exact (b (i+450) j (by omega) (by omega)).1 h

theorem uniformVeto {r : Nat} (hr : r<64) (ne : r≠31) (D s : Nat) :
    let t := delay r (D+450) s
    t%64=r ∧ Fresh t ∧ ¬Early t D ∧ Blocked (D+450) (q t) := by
  obtain ⟨p,f,b⟩ := obstruct hr ne (D+450) s (by omega)
  exact ⟨p,f,original b,b⟩

theorem noBound {r : Nat} (hr : r<64) (ne : r≠31) :
    ¬ ∃ D, ∀ t, t%64=r → Fresh t → Early t D ∨ ¬Blocked D (q t) := by
  rintro ⟨D,cover⟩
  obtain ⟨p,f,early,b⟩ := uniformVeto hr ne D 0
  rcases cover _ p f with h|h
  · exact early h
  · exact h (fun i j hi hj => b i j (by omega) (by omega))

/-- Caracterización exacta en las 64 clases, incluso con retorno o potencia. -/
theorem classify {r : Nat} (hr : r<64) :
    (∃ D, ∀ t, t%64=r → Early t D ∨ ¬Blocked D (q t)) ↔ r=31 := by
  constructor
  · rintro ⟨D,h⟩
    by_cases e : r=31
    · exact e
    · exact False.elim (noBound hr e ⟨D,fun t p _ => h t p⟩)
  · rintro rfl
    exact ⟨855,fun t p => .inl ⟨405,855,by decide,by decide,shortcutHit t p⟩⟩

/-- Deja explícita la alternativa lógica que el veto de relojes no resuelve. -/
theorem residual (t : Nat) :
    (Transfer (J (high t)) → Transfer (I (high t))) ↔
      (Converges (q t) → Converges (F (q t)) ∨ Converges (Y (I (high t)))) := by
  have xi := converges_shift (X (I (high t))) 399
  have xj := converges_shift (X (J (high t))) 849
  have yj := converges_shift (Y (J (high t))) 450
  rw [(highHit t).1] at xi
  rw [(highHit t).2] at xj
  rw [yContact] at yj
  constructor
  · intro step cx
    by_cases c : Converges (F (q t))
    · exact Or.inl c
    · exact Or.inr (step (fun u => False.elim (c (xj.mpr u))) (xi.mp cx))
  · intro h hj hx
    rcases h (xi.mpr hx) with c|c
    · exact yj.mpr (hj (xj.mp c))
    · exact c

private theorem size (r d : Nat) :
    2^(24+d) ≤ delay r d 1 ∧ delay r d 1 < 2^(25+d) := by
  have b := startLt (row r).bad (24+d)
  unfold delay atStep
  rw [Nat.mul_one,show 25+d=24+d+1 by omega,Nat.pow_succ]
  omega

/-- Un testigo por longitud binaria, en cada clase y para todo d≥8. -/
theorem bitWindow {r : Nat} (hr : r<64) (ne : r≠31) (d : Nat) (hd : 8≤d) :
    ∃ t, 2^(24+d)≤t ∧ t<2^(25+d) ∧ t%64=r ∧ Fresh t ∧ Blocked d (q t) :=
  ⟨delay r d 1,(size r d).1,(size r d).2,obstruct hr ne d 1 hd⟩

theorem bitOriginal {r : Nat} (hr : r<64) (ne : r≠31) (D : Nat) :
    ∃ t, 2^(D+474)≤t ∧ t<2^(D+475) ∧ t%64=r ∧ Fresh t ∧
      ¬ Early t D ∧ Blocked (D+450) (q t) := by
  have sz := size r (D+450)
  rw [show 24+(D+450)=D+474 by omega,show 25+(D+450)=D+475 by omega] at sz
  exact ⟨_,sz.1,sz.2,uniformVeto hr ne D 1⟩

end Mer273.Rest
