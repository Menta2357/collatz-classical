import Mer497

namespace Mer498
open TerrasClock

def t1 (M t : Nat) := Mer495.next M t
def t2 (M t : Nat) := Mer495.next M (t1 M t)
def t3 (M t : Nat) := Mer495.next M (t2 M t)
def span (M t : Nat) := t+t1 M t+t2 M t

theorem lower {M t : Nat} (hm : 64≤M) (ht : 64≤t) :
    t≤2*t2 M t ∧ t≤3*t3 M t ∧ (128≤t → 2*t≤5*t3 M t) := by
  have a := (Mer495.lengths hm t).1
  have b := (Mer495.lengths hm (Mer495.next M t)).1
  have c := (Mer495.lengths hm (Mer495.next M (Mer495.next M t))).1
  unfold t3 t2 t1
  omega

theorem upper {M : Nat} (hm : 64≤M) (t : Nat) :
    2*t3 M t≤t ∧ 6*span M t+29*t3 M t≤29*t := by
  refine ⟨Mer495.three hm t,?_⟩
  have a := (Mer495.lengths hm t).2
  have b := (Mer495.lengths hm (Mer495.next M t)).2
  have c := (Mer495.lengths hm (Mer495.next M (Mer495.next M t))).2
  unfold span t3 t2 t1
  omega

theorem physical {M t z : Nat} {P : Nat → Bool} (hm : 64≤M)
    (pos : 0<z) (lo : t≤z.log2) (good : Mer497.triple M t P z=false) :
    let w := orbit z (span M t)
    0<w ∧ t3 M t≤w.log2 ∧ w.log2≤z.log2 ∧
      M*(w.log2+t)≤M*(z.log2+t3 M t+6)+12*t ∧ P w=false := by
  simp only [Mer497.triple,Mer497.stage,Bool.or_eq_false_iff] at good
  obtain ⟨pa,la,ua,a⟩ := Mer496.physical hm pos lo good.1
  obtain ⟨pb,lb,ub,b⟩ := Mer496.physical hm pa la good.2.1
  obtain ⟨pc,lc,uc,c⟩ := Mer496.physical hm pb lb good.2.2.1
  simp only [span,t3,t2,t1,orbit_add]
  refine ⟨pc,lc,Nat.le_trans uc (Nat.le_trans ub ua),?_,good.2.2.2⟩
  have x := (Mer495.lengths hm t).2
  have y := (Mer495.lengths hm (Mer495.next M t)).2
  simp only [Nat.mul_add,Nat.mul_two] at a b c ⊢
  rw [Nat.mul_comm M 6]
  omega

-- d counts remaining triples, with no stage at d = 0.
def margin (d : Nat) := 64*3^d

def blocks : Nat → Nat → Nat → Bool
  | 0, _ => fun _ => false
  | d+1, t => Mer497.triple (margin (d+1)) t (blocks d (t3 (margin (d+1)) t))

def time : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, t => span (margin (d+1)) t + time d (t3 (margin (d+1)) t)

def last : Nat → Nat → Nat
  | 0, t => t
  | d+1, t => last d (t3 (margin (d+1)) t)

theorem margin_ge (d : Nat) : 64≤margin d := by
  simpa [margin] using Nat.mul_le_mul_left 64 (Nat.pow_pos (by decide : 0<3) (n:=d))

theorem clock (d t : Nat) : 6*time d t+29*last d t≤29*t := by
  induction d generalizing t with
  | zero => simp [time,last]
  | succ d ih =>
    rw [time,last]
    have a := (upper (margin_ge (d+1)) t).2
    have b := ih (t3 (margin (d+1)) t)
    omega

end Mer498
