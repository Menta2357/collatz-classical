import R370Words
namespace R370Multi
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def j (w : Nat) : Nat := 134207651250809339781+876488338465357824*w
def Allowed (r : Nat) : Prop := r<256 ∧ r≠32 ∧ r≠57
def init (r : Nat) : Frame :=
  ⟨3*j r+2,27*j r+20,3^14,3^16,⟨2,2⟩⟩
def start (r : Nat) := (init r).warm 47

theorem init_ok (r : Nat) : (init r).valid := by
  refine ⟨?_,by change (3:Nat)^16=3^2*3^14; decide,odd3 _,?_⟩
  · change ((27*j r+20:Nat):Int)=9*((3*j r+2:Nat):Int)+2
    omega
  · change (2:Nat)=0 → (0:Int)≤2
    omega

theorem start_ok (r : Nat) : (start r).valid := Frame.warm_ok (init_ok r) 47

theorem start_shows (r u : Nat) :
    (start r).Shows u (iter (3*j (r+256*u)+2) 47) (iter (27*j (r+256*u)+20) 47) := by
  apply Frame.warm_shows (t:=47) (l:=0)
  left
  change 3*j (r+256*u)+2=3*j r+2+3^14*(2^47*u) ∧
    27*j (r+256*u)+20=27*j r+20+3^16*(2^47*u)
  unfold j
  constructor <;> omega

-- These are the guards for the physical language only. Nothing here assumes
-- that j(w) is live, or that its index lies outside an earlier cut.
def Admits (r : Nat) (es : List Bit) (w : Nat) : Prop :=
  Allowed r ∧ accept (start r).s es=true ∧
  w%(256*2^es.length)=r+256*(start r).decode es 0

def param (r : Nat) (es : List Bit) (v : Nat) : Nat :=
  r+256*(start r).decode es v

theorem class_iff (r : Nat) (hr : Allowed r) (es : List Bit) (w : Nat) :
    w%(256*2^es.length)=r+256*(start r).decode es 0 ↔
      ∃ v, w=param r es v := by
  have E (v : Nat) : param r es v=r+256*(start r).decode es 0+256*2^es.length*v := by
    unfold param
    rw [Frame.decode_form,Nat.mul_add,←Nat.add_assoc,Nat.mul_assoc 256]
  constructor
  · intro eq
    refine ⟨w/(256*2^es.length),?_⟩
    rw [E,←eq,Nat.mod_add_div]
  · rintro ⟨v,rfl⟩
    have := Frame.decode_lt (start r) es
    have := hr.1
    rw [E,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem word_meets {r w : Nat} {es : List Bit} (h : Admits r es w) :
    iter (3*j w+2) (47+es.length)=iter (27*j w+20) (47+es.length) := by
  obtain ⟨v,rfl⟩ := (class_iff r h.1 es w).mp h.2.2
  exact Frame.word_sound _ (start_ok r) es h.2.1 (v:=v) (start_shows _ _)

theorem cylinder_meets (r : Nat) (es : List Bit) (hr : Allowed r)
    (yes : accept (start r).s es=true) (v : Nat) :
    let i := j (param r es v)
    iter (3*i+2) (47+es.length)=iter (27*i+20) (47+es.length) :=
  word_meets (r:=r) (es:=es) ⟨hr,yes,(class_iff r hr es _).mpr ⟨v,rfl⟩⟩

theorem word_disjoint {r r' w : Nat} {es fs : List Bit}
    (a : Admits r es w) (b : Admits r' fs w) (len : es.length=fs.length) :
    r=r' ∧ es=fs := by
  have hr := a.1.1
  have hs := b.1.1
  have H := a.2.2
  rw [len,b.2.2] at H
  have eq : r=r' := by omega
  subst r'
  exact ⟨rfl,Frame.decode_injective (start_ok r) len (by omega)⟩

end R370Multi
