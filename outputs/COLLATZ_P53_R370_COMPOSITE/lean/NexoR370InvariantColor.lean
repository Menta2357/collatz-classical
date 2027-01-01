import Selector370Coverage
open Pruned370 Selector370Data Selector370Good
namespace NexoR370InvariantColor
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable (C : Nat → Prop)
def CTransfer (i : Nat) : Prop := C (3*i+2) → C (27*i+20)
theorem color_shift (inv : ∀ n, C (step n) ↔ C n) (n k : Nat) : C (orbit n k) ↔ C n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact (ih (step n)).trans (inv n)
theorem meet_color (inv : ∀ n, C (step n) ↔ C n) (p : Prog) (k : Nat) (q : Prog) (l : Nat)
    (ok : meet p k q l=true) (v : Nat) : C (q.eval v) → C (p.eval v) := by
  intro H
  apply (color_shift C inv _ k).mp
  rw [meet_sound p k q l ok v]
  exact (color_shift C inv _ l).mpr H
def CLocalTest (t : Tree) : Prop := ∀ s, TreeUses t s → CTransfer C (27*s)
def CDescent (a d : Nat) : Prop := ∀ v, ∃ m, 0<m ∧ m<a+d*v ∧ (C m → C (a+d*v))
theorem path_color (inv : ∀ n, C (step n) ↔ C n) (p target : Prog) (last dest : Nat) (hs : List Hop)
    (ok : PathOK p target last dest hs=true) (v : Nat)
    (tests : ∀ h ∈ hs, CTransfer C (27*h.param.eval v)) :
    C (target.eval v) → C (p.eval v) := by
  induction hs generalizing p with
  | nil => exact meet_color C inv p last target dest ok v
  | cons h hs ih =>
    simp only [PathOK,Bool.and_eq_true] at ok
    obtain ⟨⟨hy,hx⟩,rest⟩:=ok
    intro ht
    have hn:=ih h.next rest (fun g hg=>tests g (List.mem_cons_of_mem _ hg)) ht
    have cx:=meet_color C inv (xp h.param) h.lx h.next h.rev hx v hn
    rw [xp_eval] at cx
    have cy:=tests h (List.mem_cons_self ..) cx
    have Y : C ((yp h.param).eval v) := by rwa [yp_eval]
    exact meet_color C inv p h.f (yp h.param) h.ly hy v Y
theorem row_color (inv : ∀ n, C (step n) ↔ C n) (p : Prog) (r : Row) (ok : rowOK p r=true)
    (tests : CLocalTest C (.leaf r)) : CDescent C p.a p.d := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨ha,hb,hd,he⟩,hp⟩:=ok
  intro v
  refine ⟨r.target.eval v,?_,?_,path_color C inv p r.target r.last r.dest r.path hp v ?_⟩
  · unfold Prog.eval; omega
  · exact Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right v he)
  · intro h mem
    exact tests _ ⟨h,mem,v,rfl⟩
theorem glue_color {a d : Nat} (hl : CDescent C a (2*d)) (hr : CDescent C (a+d) (2*d)) : CDescent C a d := by
  intro v
  by_cases e : v%2=0
  · have eq : a+d*v=a+(2*d)*(v/2) := by
      conv => lhs; rw [show v=2*(v/2) by omega]
      rw [← Nat.mul_assoc,Nat.mul_comm d 2]
    rw [eq]
    exact hl (v/2)
  · have eq : a+d*v=a+d+(2*d)*(v/2) := by
      conv => lhs; rw [show v=1+2*(v/2) by omega]
      rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm d 2,Nat.add_assoc]
    rw [eq]
    exact hr (v/2)
theorem tree_color (inv : ∀ n, C (step n) ↔ C n) (a d : Nat) (t : Tree) (ok : treeOK a d t=true)
    (tests : CLocalTest C t) : CDescent C a d := by
  induction t generalizing a d with
  | leaf r => exact row_color C inv ⟨a,d⟩ r ok tests
  | fork l r il ir =>
    simp only [treeOK,Bool.and_eq_true] at ok
    exact glue_color C (il _ _ ok.1 (fun s h => tests s (.inl h))) (ir _ _ ok.2 (fun s h => tests s (.inr h)))
theorem full_color (inv : ∀ n, C (step n) ↔ C n) (oneC : C 1) (covered : CDescent C 3 4) : ∀ n : Nat, 0<n → C n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos
    by_cases one : n=1
    · subst n
      exact oneC
    · by_cases even : n%2=0
      · have step1 : orbit n 1=n/2 := by simp [orbit,step];omega
        apply (color_shift C inv n 1).mp
        rw [step1]
        exact ih _ (by omega) (by omega)
      · by_cases q : n%4=1
        · have step2 : orbit n 2=(3*n+1)/4 := by
            simp only [orbit,step]
            have odd : n%2=1 := by omega
            rw [if_pos odd]
            have ev : (3*n+1)/2%2≠1 := by omega
            rw [if_neg ev]
            omega
          apply (color_shift C inv n 2).mp
          rw [step2]
          exact ih _ (by omega) (by omega)
        · have eq : n=3+4*(n/4) := by omega
          obtain ⟨m,hm,lt,imp⟩:=covered (n/4)
          rw [←eq] at lt imp
          exact imp (ih _ lt hm)
theorem route_color (inv : ∀ n, C (step n) ↔ C n) (bank : List Prog) (r : Route)
    (ok : RouteOK bank r = true) (v : Nat)
    (ih : ∀ t, t < r.p.eval v → Domain bank t → CTransfer C (27*t)) :
    CTransfer C (27*r.p.eval v) := by
  simp only [RouteOK,Bool.and_eq_true,List.all_eq_true] at ok
  intro hx
  have cx : C ((xp r.p).eval v) := by rwa [xp_eval]
  have cy := path_color C inv (yp r.p) (xp r.p) r.last r.dest
    (r.hs.map LowerHop.hop) ok.1 v (by
      intro h hm
      obtain ⟨g,gm,eq⟩:=List.mem_map.mp hm
      subst h
      obtain ⟨dom,lt⟩:=lower_valid bank r.p g (ok.2 g gm) v
      exact ih _ lt dom) cx
  rwa [yp_eval] at cy

theorem reduce_color (inv : ∀ n, C (step n) ↔ C n) (root : Index) (ok : good root root = true)
 (test : ∀ s, Rem root s → CTransfer C (27*s)) :
 ∀ s, Idom root s → CTransfer C (27*s) := by
 intro s
 induction s using Nat.strongRecOn with
 | ind s ih =>
   rintro ⟨p,v,hp,eq⟩
   cases he : find root p with
   | none => simp [has,he] at hp
   | some e =>
     obtain ⟨ek,valid⟩ := find_valid root root ok p e he
     cases e with
     | rest q =>
       change q=p at ek
       subst q
       exact test s ⟨p,v,he,eq⟩
     | paid r bank =>
       change r.p=p at ek
       simp only [entryOK,Bool.and_eq_true,List.all_eq_true] at valid
       subst s
       rw [← ek]
       apply route_color C inv bank r valid.1 v
       intro t lt dom
       obtain ⟨b,bm,u,te⟩:=dom
       exact ih t (by rwa [ek] at lt) ⟨b,u,valid.2 b bm,te⟩

def CSparseTest : Prop := ∀ s, Pruned370Final.Uses s → CTransfer C (27*s)
theorem local00 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 3 16 :=
  tree_color C inv 3 16 Pruned370Piece00.cert Pruned370Piece00.certOK (fun s h => test s ⟨⟨0,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local01 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 11 32 :=
  tree_color C inv 11 32 Pruned370Piece01.cert Pruned370Piece01.certOK (fun s h => test s ⟨⟨1,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local02 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 27 512 :=
  tree_color C inv 27 512 Pruned370Piece02.cert Pruned370Piece02.certOK (fun s h => test s ⟨⟨2,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local03 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 283 1024 :=
  tree_color C inv 283 1024 Pruned370Piece03.cert Pruned370Piece03.certOK (fun s h => test s ⟨⟨3,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local04 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 795 2048 :=
  tree_color C inv 795 2048 Pruned370Piece04.cert Pruned370Piece04.certOK (fun s h => test s ⟨⟨4,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local05 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 1819 2048 :=
  tree_color C inv 1819 2048 Pruned370Piece05.cert Pruned370Piece05.certOK (fun s h => test s ⟨⟨5,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local06 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 155 256 :=
  tree_color C inv 155 256 Pruned370Piece06.cert Pruned370Piece06.certOK (fun s h => test s ⟨⟨6,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local07 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 91 4096 :=
  tree_color C inv 91 4096 Pruned370Piece07.cert Pruned370Piece07.certOK (fun s h => test s ⟨⟨7,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local08 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 2139 4096 :=
  tree_color C inv 2139 4096 Pruned370Piece08.cert Pruned370Piece08.certOK (fun s h => test s ⟨⟨8,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local09 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 1115 2048 :=
  tree_color C inv 1115 2048 Pruned370Piece09.cert Pruned370Piece09.certOK (fun s h => test s ⟨⟨9,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local10 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 603 1024 :=
  tree_color C inv 603 1024 Pruned370Piece10.cert Pruned370Piece10.certOK (fun s h => test s ⟨⟨10,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local11 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 347 512 :=
  tree_color C inv 347 512 Pruned370Piece11.cert Pruned370Piece11.certOK (fun s h => test s ⟨⟨11,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local12 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 219 256 :=
  tree_color C inv 219 256 Pruned370Piece12.cert Pruned370Piece12.certOK (fun s h => test s ⟨⟨12,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local13 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 59 128 :=
  tree_color C inv 59 128 Pruned370Piece13.cert Pruned370Piece13.certOK (fun s h => test s ⟨⟨13,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local14 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 123 256 :=
  tree_color C inv 123 256 Pruned370Piece14.cert Pruned370Piece14.certOK (fun s h => test s ⟨⟨14,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local15 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 251 2048 :=
  tree_color C inv 251 2048 Pruned370Piece15.cert Pruned370Piece15.certOK (fun s h => test s ⟨⟨15,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local16 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 1275 2048 :=
  tree_color C inv 1275 2048 Pruned370Piece16.cert Pruned370Piece16.certOK (fun s h => test s ⟨⟨16,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local17 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 763 1024 :=
  tree_color C inv 763 1024 Pruned370Piece17.cert Pruned370Piece17.certOK (fun s h => test s ⟨⟨17,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local18 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 507 512 :=
  tree_color C inv 507 512 Pruned370Piece18.cert Pruned370Piece18.certOK (fun s h => test s ⟨⟨18,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local19 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 7 128 :=
  tree_color C inv 7 128 Pruned370Piece19.cert Pruned370Piece19.certOK (fun s h => test s ⟨⟨19,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local20 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 71 512 :=
  tree_color C inv 71 512 Pruned370Piece20.cert Pruned370Piece20.certOK (fun s h => test s ⟨⟨20,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local21 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 327 4096 :=
  tree_color C inv 327 4096 Pruned370Piece21.cert Pruned370Piece21.certOK (fun s h => test s ⟨⟨21,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local22 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 2375 4096 :=
  tree_color C inv 2375 4096 Pruned370Piece22.cert Pruned370Piece22.certOK (fun s h => test s ⟨⟨22,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local23 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 1351 2048 :=
  tree_color C inv 1351 2048 Pruned370Piece23.cert Pruned370Piece23.certOK (fun s h => test s ⟨⟨23,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local24 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 839 1024 :=
  tree_color C inv 839 1024 Pruned370Piece24.cert Pruned370Piece24.certOK (fun s h => test s ⟨⟨24,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local25 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 199 256 :=
  tree_color C inv 199 256 Pruned370Piece25.cert Pruned370Piece25.certOK (fun s h => test s ⟨⟨25,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local26 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 39 256 :=
  tree_color C inv 39 256 Pruned370Piece26.cert Pruned370Piece26.certOK (fun s h => test s ⟨⟨26,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local27 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 167 512 :=
  tree_color C inv 167 512 Pruned370Piece27.cert Pruned370Piece27.certOK (fun s h => test s ⟨⟨27,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local28 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 423 512 :=
  tree_color C inv 423 512 Pruned370Piece28.cert Pruned370Piece28.certOK (fun s h => test s ⟨⟨28,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local29 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 103 512 :=
  tree_color C inv 103 512 Pruned370Piece29.cert Pruned370Piece29.certOK (fun s h => test s ⟨⟨29,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local30 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 359 1024 :=
  tree_color C inv 359 1024 Pruned370Piece30.cert Pruned370Piece30.certOK (fun s h => test s ⟨⟨30,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local31 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 871 1024 :=
  tree_color C inv 871 1024 Pruned370Piece31.cert Pruned370Piece31.certOK (fun s h => test s ⟨⟨31,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local32 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 231 1024 :=
  tree_color C inv 231 1024 Pruned370Piece32.cert Pruned370Piece32.certOK (fun s h => test s ⟨⟨32,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local33 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 743 1024 :=
  tree_color C inv 743 1024 Pruned370Piece33.cert Pruned370Piece33.certOK (fun s h => test s ⟨⟨33,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local34 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 487 512 :=
  tree_color C inv 487 512 Pruned370Piece34.cert Pruned370Piece34.certOK (fun s h => test s ⟨⟨34,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local35 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 23 32 :=
  tree_color C inv 23 32 Pruned370Piece35.cert Pruned370Piece35.certOK (fun s h => test s ⟨⟨35,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local36 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 15 128 :=
  tree_color C inv 15 128 Pruned370Piece36.cert Pruned370Piece36.certOK (fun s h => test s ⟨⟨36,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local37 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 79 256 :=
  tree_color C inv 79 256 Pruned370Piece37.cert Pruned370Piece37.certOK (fun s h => test s ⟨⟨37,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local38 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 207 1024 :=
  tree_color C inv 207 1024 Pruned370Piece38.cert Pruned370Piece38.certOK (fun s h => test s ⟨⟨38,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local39 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 719 1024 :=
  tree_color C inv 719 1024 Pruned370Piece39.cert Pruned370Piece39.certOK (fun s h => test s ⟨⟨39,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local40 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 463 512 :=
  tree_color C inv 463 512 Pruned370Piece40.cert Pruned370Piece40.certOK (fun s h => test s ⟨⟨40,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local41 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 47 128 :=
  tree_color C inv 47 128 Pruned370Piece41.cert Pruned370Piece41.certOK (fun s h => test s ⟨⟨41,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local42 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 111 512 :=
  tree_color C inv 111 512 Pruned370Piece42.cert Pruned370Piece42.certOK (fun s h => test s ⟨⟨42,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local43 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 367 512 :=
  tree_color C inv 367 512 Pruned370Piece43.cert Pruned370Piece43.certOK (fun s h => test s ⟨⟨43,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local44 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 239 1024 :=
  tree_color C inv 239 1024 Pruned370Piece44.cert Pruned370Piece44.certOK (fun s h => test s ⟨⟨44,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local45 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 751 1024 :=
  tree_color C inv 751 1024 Pruned370Piece45.cert Pruned370Piece45.certOK (fun s h => test s ⟨⟨45,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local46 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 495 512 :=
  tree_color C inv 495 512 Pruned370Piece46.cert Pruned370Piece46.certOK (fun s h => test s ⟨⟨46,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local47 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 31 256 :=
  tree_color C inv 31 256 Pruned370Piece47.cert Pruned370Piece47.certOK (fun s h => test s ⟨⟨47,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local48 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 159 256 :=
  tree_color C inv 159 256 Pruned370Piece48.cert Pruned370Piece48.certOK (fun s h => test s ⟨⟨48,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local49 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 95 256 :=
  tree_color C inv 95 256 Pruned370Piece49.cert Pruned370Piece49.certOK (fun s h => test s ⟨⟨49,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local50 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 223 512 :=
  tree_color C inv 223 512 Pruned370Piece50.cert Pruned370Piece50.certOK (fun s h => test s ⟨⟨50,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local51 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 479 1024 :=
  tree_color C inv 479 1024 Pruned370Piece51.cert Pruned370Piece51.certOK (fun s h => test s ⟨⟨51,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local52 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 991 1024 :=
  tree_color C inv 991 1024 Pruned370Piece52.cert Pruned370Piece52.certOK (fun s h => test s ⟨⟨52,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local53 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 63 256 :=
  tree_color C inv 63 256 Pruned370Piece53.cert Pruned370Piece53.certOK (fun s h => test s ⟨⟨53,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local54 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 191 512 :=
  tree_color C inv 191 512 Pruned370Piece54.cert Pruned370Piece54.certOK (fun s h => test s ⟨⟨54,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local55 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 447 512 :=
  tree_color C inv 447 512 Pruned370Piece55.cert Pruned370Piece55.certOK (fun s h => test s ⟨⟨55,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local56 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 127 256 :=
  tree_color C inv 127 256 Pruned370Piece56.cert Pruned370Piece56.certOK (fun s h => test s ⟨⟨56,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local57 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 255 512 :=
  tree_color C inv 255 512 Pruned370Piece57.cert Pruned370Piece57.certOK (fun s h => test s ⟨⟨57,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local58 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 511 1024 :=
  tree_color C inv 511 1024 Pruned370Piece58.cert Pruned370Piece58.certOK (fun s h => test s ⟨⟨58,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local59 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 1023 2048 :=
  tree_color C inv 1023 2048 Pruned370Piece59.cert Pruned370Piece59.certOK (fun s h => test s ⟨⟨59,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem local60 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 2047 2048 :=
  tree_color C inv 2047 2048 Pruned370Piece60.cert Pruned370Piece60.certOK (fun s h => test s ⟨⟨60,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩)
theorem all3 (inv : ∀ n, C (step n) ↔ C n) (test : CSparseTest C) : CDescent C 3 4 := (glue_color C (glue_color C (local00 C inv test) (glue_color C (local01 C inv test) (glue_color C (glue_color C (glue_color C (glue_color C (local02 C inv test) (glue_color C (local03 C inv test) (glue_color C (local04 C inv test) (local05 C inv test)))) (local06 C inv test)) (glue_color C (glue_color C (glue_color C (glue_color C (glue_color C (local07 C inv test) (local08 C inv test)) (local09 C inv test)) (local10 C inv test)) (local11 C inv test)) (local12 C inv test))) (glue_color C (local13 C inv test) (glue_color C (local14 C inv test) (glue_color C (glue_color C (glue_color C (local15 C inv test) (local16 C inv test)) (local17 C inv test)) (local18 C inv test))))))) (glue_color C (glue_color C (glue_color C (glue_color C (local19 C inv test) (glue_color C (glue_color C (local20 C inv test) (glue_color C (glue_color C (glue_color C (local21 C inv test) (local22 C inv test)) (local23 C inv test)) (local24 C inv test))) (local25 C inv test))) (glue_color C (glue_color C (local26 C inv test) (glue_color C (local27 C inv test) (local28 C inv test))) (glue_color C (glue_color C (local29 C inv test) (glue_color C (local30 C inv test) (local31 C inv test))) (glue_color C (glue_color C (local32 C inv test) (local33 C inv test)) (local34 C inv test))))) (local35 C inv test)) (glue_color C (glue_color C (glue_color C (local36 C inv test) (glue_color C (local37 C inv test) (glue_color C (glue_color C (local38 C inv test) (local39 C inv test)) (local40 C inv test)))) (glue_color C (local41 C inv test) (glue_color C (glue_color C (local42 C inv test) (local43 C inv test)) (glue_color C (glue_color C (local44 C inv test) (local45 C inv test)) (local46 C inv test))))) (glue_color C (glue_color C (glue_color C (local47 C inv test) (local48 C inv test)) (glue_color C (local49 C inv test) (glue_color C (local50 C inv test) (glue_color C (local51 C inv test) (local52 C inv test))))) (glue_color C (glue_color C (local53 C inv test) (glue_color C (local54 C inv test) (local55 C inv test))) (glue_color C (local56 C inv test) (glue_color C (local57 C inv test) (glue_color C (local58 C inv test) (glue_color C (local59 C inv test) (local60 C inv test))))))))))
theorem reduced_color (inv : ∀ n, C (step n) ↔ C n) (oneC : C 1) (test : ∀ s, Rem root s → CTransfer C (27*s)) :
  ∀ n : Nat, 0<n → C n := by
  apply full_color C inv oneC
  apply all3 C inv
  intro s h
  obtain ⟨k,used⟩ := h
  exact reduce_color C inv root rootGood test s (covers_sound root _ (Selector370Coverage.allCover k) s used)
#print axioms reduced_color
end NexoR370InvariantColor
