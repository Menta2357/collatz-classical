import Pruned370Core
namespace Pruned370
set_option maxHeartbeats 6000000

def Domain (bank : List Prog) (s : Nat) : Prop :=
  ∃ p ∈ bank, ∃ v, s = p.eval v

def Reparam (b : Prog) (u q : Nat) : Prog :=
  ⟨b.a+b.d*u,b.d*q⟩

theorem reparam_eval (b : Prog) (u q v : Nat) :
    (Reparam b u q).eval v = b.eval (u+q*v) := by
  simp [Reparam,Prog.eval,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

structure LowerHop where
  hop : Hop
  base : Prog
  u : Nat
  q : Nat
  deriving Repr

def lowerOK (bank : List Prog) (p : Prog) (h : LowerHop) : Bool :=
  bank.contains h.base &&
  decide (h.hop.param = Reparam h.base h.u h.q ∧
          h.hop.param.a < p.a ∧ h.hop.param.d ≤ p.d)

theorem lower_valid (bank : List Prog) (p : Prog) (h : LowerHop)
    (ok : lowerOK bank p h = true) (v : Nat) :
    Domain bank (h.hop.param.eval v) ∧ h.hop.param.eval v < p.eval v := by
  simp only [lowerOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  have mem : h.base ∈ bank := List.contains_iff_mem.mp ok.1
  obtain ⟨eq,ha,hd⟩ := ok.2
  constructor
  · exact ⟨h.base,mem,h.u+h.q*v,by rw [eq,reparam_eval]⟩
  · exact Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right v hd)

structure Route where
  p : Prog
  last : Nat
  dest : Nat
  hs : List LowerHop
  deriving Repr

def RouteOK (bank : List Prog) (r : Route) : Bool :=
  PathOK (yp r.p) (xp r.p) r.last r.dest (r.hs.map LowerHop.hop) &&
    r.hs.all (lowerOK bank r.p)

theorem route_sound (bank : List Prog) (r : Route)
    (ok : RouteOK bank r = true) (v : Nat)
    (ih : ∀ t, t < r.p.eval v → Domain bank t → Transfer (27*t)) :
    Transfer (27*r.p.eval v) := by
  simp only [RouteOK,Bool.and_eq_true,List.all_eq_true] at ok
  intro hx
  have cx : Conv ((xp r.p).eval v) := by rwa [xp_eval]
  have cy := path_sound (yp r.p) (xp r.p) r.last r.dest
    (r.hs.map LowerHop.hop) ok.1 v (by
      intro h hm
      obtain ⟨g,gm,eq⟩:=List.mem_map.mp hm
      subst h
      obtain ⟨dom,lt⟩:=lower_valid bank r.p g (ok.2 g gm) v
      exact ih _ lt dom) cx
  rwa [yp_eval] at cy

def Reduced (bank rest : List Prog) (routes : List Route) : Prop :=
  (∀ p ∈ bank, p ∈ rest ∨ ∃ r ∈ routes, r.p = p ∧ RouteOK bank r = true)

theorem reduce_domain (bank rest : List Prog) (routes : List Route)
    (coverage : Reduced bank rest routes)
    (test : ∀ s, Domain rest s → Transfer (27*s)) :
    ∀ s, Domain bank s → Transfer (27*s) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rintro ⟨p,pm,v,eq⟩
    rcases coverage p pm with hr | ⟨r,_,ep,ok⟩
    · exact test s ⟨p,hr,v,eq⟩
    · subst s
      rw [← ep]
      exact route_sound bank r ok v (fun t ht hd => ih t (by rwa [ep] at ht) hd)
end Pruned370
