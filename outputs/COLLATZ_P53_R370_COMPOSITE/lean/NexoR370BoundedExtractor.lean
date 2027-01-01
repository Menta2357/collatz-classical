import NexoR370ComponentExtractor
import NexoReserveMinimalGate
open Pruned370 Selector370Data Selector370Good
namespace NexoR370BoundedExtractor
open NexoR370InvariantColor NexoR370ComponentExtractor
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def B : Nat := 22729578
def Yval (s : Nat) := 729*s+20
def BoundOK (a d : Nat) : Tree → Bool
  | .leaf r => r.path.all (fun h => decide (729*h.param.a+20≤B*a ∧ 729*h.param.d≤B*d))
  | .fork l r => BoundOK a (2*d) l && BoundOK (a+d) (2*d) r
theorem hop_bound (p : Prog) (h : Hop) (v : Nat)
    (ok : 729*h.param.a+20≤B*p.a ∧ 729*h.param.d≤B*p.d) :
    Yval (h.param.eval v)≤B*p.eval v := by
  obtain ⟨ha,hd⟩:=ok
  have H := Nat.mul_le_mul_right v hd
  simp only [Yval,Prog.eval,Nat.mul_add,←Nat.mul_assoc] at *
  omega
variable (C : Nat → Prop)
theorem tree_bound (inv : ∀ n,C (step n)↔C n) (a d : Nat) (t : Tree)
    (ok : treeOK a d t=true) (bound : BoundOK a d t=true) (v : Nat)
    (test : ∀ s, TreeUses t s → Yval s≤B*(a+d*v) → CTransfer C (27*s)) :
    ∃ m, 0<m ∧ m<a+d*v ∧ (C m→C (a+d*v)) := by
  induction t generalizing a d v with
  | leaf r =>
    simp only [treeOK,rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ha,hb,hd,he⟩,hp⟩:=ok
    refine ⟨r.target.eval v,?_,?_,path_color C inv ⟨a,d⟩ r.target r.last r.dest r.path hp v ?_⟩
    · unfold Prog.eval; omega
    · exact Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right v he)
    · intro h mem
      have hbnd := of_decide_eq_true (List.all_eq_true.mp bound h mem)
      exact test _ ⟨h,mem,v,rfl⟩ (hop_bound ⟨a,d⟩ h v hbnd)
  | fork l r il ir =>
    simp only [treeOK,Bool.and_eq_true] at ok
    simp only [BoundOK,Bool.and_eq_true] at bound
    by_cases e : v%2=0
    · have eq : a+d*v=a+(2*d)*(v/2) := by
        conv => lhs; rw [show v=2*(v/2) by omega]
        rw [←Nat.mul_assoc,Nat.mul_comm d 2]
      rw [eq]
      exact il _ _ ok.1 bound.1 (v/2) (fun s hs H => test s (.inl hs) (by rwa [eq]))
    · have eq : a+d*v=a+d+(2*d)*(v/2) := by
        conv => lhs; rw [show v=1+2*(v/2) by omega]
        rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm d 2,Nat.add_assoc]
      rw [eq]
      exact ir _ _ ok.2 bound.2 (v/2) (fun s hs H => test s (.inr hs) (by rwa [eq]))
def BDescent (a d : Nat) : Prop :=
  ∀ v, (∀ s, Pruned370Final.Uses s → Yval s≤B*(a+d*v) → CTransfer C (27*s)) →
    ∃ m, 0<m ∧ m<a+d*v ∧ (C m→C (a+d*v))
theorem glue_bound {a d : Nat} (hl : BDescent C a (2*d)) (hr : BDescent C (a+d) (2*d)) : BDescent C a d := by
  intro v test
  by_cases e : v%2=0
  · have eq : a+d*v=a+(2*d)*(v/2) := by
      conv => lhs; rw [show v=2*(v/2) by omega]
      rw [←Nat.mul_assoc,Nat.mul_comm d 2]
    rw [eq]
    exact hl (v/2) (fun s h H =>test s h (by rwa [eq]))
  · have eq : a+d*v=a+d+(2*d)*(v/2) := by
      conv => lhs; rw [show v=1+2*(v/2) by omega]
      rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm d 2,Nat.add_assoc]
    rw [eq]
    exact hr (v/2) (fun s h H =>test s h (by rwa [eq]))
theorem local00 (inv : ∀ n,C (step n)↔C n) : BDescent C 3 16 := by
  intro v test
  exact tree_bound C inv 3 16 Pruned370Piece00.cert Pruned370Piece00.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨0,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local01 (inv : ∀ n,C (step n)↔C n) : BDescent C 11 32 := by
  intro v test
  exact tree_bound C inv 11 32 Pruned370Piece01.cert Pruned370Piece01.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨1,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local02 (inv : ∀ n,C (step n)↔C n) : BDescent C 27 512 := by
  intro v test
  exact tree_bound C inv 27 512 Pruned370Piece02.cert Pruned370Piece02.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨2,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local03 (inv : ∀ n,C (step n)↔C n) : BDescent C 283 1024 := by
  intro v test
  exact tree_bound C inv 283 1024 Pruned370Piece03.cert Pruned370Piece03.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨3,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local04 (inv : ∀ n,C (step n)↔C n) : BDescent C 795 2048 := by
  intro v test
  exact tree_bound C inv 795 2048 Pruned370Piece04.cert Pruned370Piece04.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨4,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local05 (inv : ∀ n,C (step n)↔C n) : BDescent C 1819 2048 := by
  intro v test
  exact tree_bound C inv 1819 2048 Pruned370Piece05.cert Pruned370Piece05.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨5,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local06 (inv : ∀ n,C (step n)↔C n) : BDescent C 155 256 := by
  intro v test
  exact tree_bound C inv 155 256 Pruned370Piece06.cert Pruned370Piece06.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨6,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local07 (inv : ∀ n,C (step n)↔C n) : BDescent C 91 4096 := by
  intro v test
  exact tree_bound C inv 91 4096 Pruned370Piece07.cert Pruned370Piece07.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨7,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local08 (inv : ∀ n,C (step n)↔C n) : BDescent C 2139 4096 := by
  intro v test
  exact tree_bound C inv 2139 4096 Pruned370Piece08.cert Pruned370Piece08.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨8,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local09 (inv : ∀ n,C (step n)↔C n) : BDescent C 1115 2048 := by
  intro v test
  exact tree_bound C inv 1115 2048 Pruned370Piece09.cert Pruned370Piece09.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨9,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local10 (inv : ∀ n,C (step n)↔C n) : BDescent C 603 1024 := by
  intro v test
  exact tree_bound C inv 603 1024 Pruned370Piece10.cert Pruned370Piece10.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨10,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local11 (inv : ∀ n,C (step n)↔C n) : BDescent C 347 512 := by
  intro v test
  exact tree_bound C inv 347 512 Pruned370Piece11.cert Pruned370Piece11.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨11,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local12 (inv : ∀ n,C (step n)↔C n) : BDescent C 219 256 := by
  intro v test
  exact tree_bound C inv 219 256 Pruned370Piece12.cert Pruned370Piece12.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨12,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local13 (inv : ∀ n,C (step n)↔C n) : BDescent C 59 128 := by
  intro v test
  exact tree_bound C inv 59 128 Pruned370Piece13.cert Pruned370Piece13.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨13,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local14 (inv : ∀ n,C (step n)↔C n) : BDescent C 123 256 := by
  intro v test
  exact tree_bound C inv 123 256 Pruned370Piece14.cert Pruned370Piece14.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨14,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local15 (inv : ∀ n,C (step n)↔C n) : BDescent C 251 2048 := by
  intro v test
  exact tree_bound C inv 251 2048 Pruned370Piece15.cert Pruned370Piece15.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨15,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local16 (inv : ∀ n,C (step n)↔C n) : BDescent C 1275 2048 := by
  intro v test
  exact tree_bound C inv 1275 2048 Pruned370Piece16.cert Pruned370Piece16.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨16,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local17 (inv : ∀ n,C (step n)↔C n) : BDescent C 763 1024 := by
  intro v test
  exact tree_bound C inv 763 1024 Pruned370Piece17.cert Pruned370Piece17.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨17,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local18 (inv : ∀ n,C (step n)↔C n) : BDescent C 507 512 := by
  intro v test
  exact tree_bound C inv 507 512 Pruned370Piece18.cert Pruned370Piece18.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨18,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local19 (inv : ∀ n,C (step n)↔C n) : BDescent C 7 128 := by
  intro v test
  exact tree_bound C inv 7 128 Pruned370Piece19.cert Pruned370Piece19.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨19,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local20 (inv : ∀ n,C (step n)↔C n) : BDescent C 71 512 := by
  intro v test
  exact tree_bound C inv 71 512 Pruned370Piece20.cert Pruned370Piece20.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨20,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local21 (inv : ∀ n,C (step n)↔C n) : BDescent C 327 4096 := by
  intro v test
  exact tree_bound C inv 327 4096 Pruned370Piece21.cert Pruned370Piece21.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨21,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local22 (inv : ∀ n,C (step n)↔C n) : BDescent C 2375 4096 := by
  intro v test
  exact tree_bound C inv 2375 4096 Pruned370Piece22.cert Pruned370Piece22.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨22,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local23 (inv : ∀ n,C (step n)↔C n) : BDescent C 1351 2048 := by
  intro v test
  exact tree_bound C inv 1351 2048 Pruned370Piece23.cert Pruned370Piece23.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨23,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local24 (inv : ∀ n,C (step n)↔C n) : BDescent C 839 1024 := by
  intro v test
  exact tree_bound C inv 839 1024 Pruned370Piece24.cert Pruned370Piece24.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨24,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local25 (inv : ∀ n,C (step n)↔C n) : BDescent C 199 256 := by
  intro v test
  exact tree_bound C inv 199 256 Pruned370Piece25.cert Pruned370Piece25.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨25,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local26 (inv : ∀ n,C (step n)↔C n) : BDescent C 39 256 := by
  intro v test
  exact tree_bound C inv 39 256 Pruned370Piece26.cert Pruned370Piece26.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨26,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local27 (inv : ∀ n,C (step n)↔C n) : BDescent C 167 512 := by
  intro v test
  exact tree_bound C inv 167 512 Pruned370Piece27.cert Pruned370Piece27.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨27,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local28 (inv : ∀ n,C (step n)↔C n) : BDescent C 423 512 := by
  intro v test
  exact tree_bound C inv 423 512 Pruned370Piece28.cert Pruned370Piece28.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨28,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local29 (inv : ∀ n,C (step n)↔C n) : BDescent C 103 512 := by
  intro v test
  exact tree_bound C inv 103 512 Pruned370Piece29.cert Pruned370Piece29.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨29,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local30 (inv : ∀ n,C (step n)↔C n) : BDescent C 359 1024 := by
  intro v test
  exact tree_bound C inv 359 1024 Pruned370Piece30.cert Pruned370Piece30.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨30,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local31 (inv : ∀ n,C (step n)↔C n) : BDescent C 871 1024 := by
  intro v test
  exact tree_bound C inv 871 1024 Pruned370Piece31.cert Pruned370Piece31.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨31,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local32 (inv : ∀ n,C (step n)↔C n) : BDescent C 231 1024 := by
  intro v test
  exact tree_bound C inv 231 1024 Pruned370Piece32.cert Pruned370Piece32.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨32,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local33 (inv : ∀ n,C (step n)↔C n) : BDescent C 743 1024 := by
  intro v test
  exact tree_bound C inv 743 1024 Pruned370Piece33.cert Pruned370Piece33.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨33,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local34 (inv : ∀ n,C (step n)↔C n) : BDescent C 487 512 := by
  intro v test
  exact tree_bound C inv 487 512 Pruned370Piece34.cert Pruned370Piece34.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨34,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local35 (inv : ∀ n,C (step n)↔C n) : BDescent C 23 32 := by
  intro v test
  exact tree_bound C inv 23 32 Pruned370Piece35.cert Pruned370Piece35.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨35,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local36 (inv : ∀ n,C (step n)↔C n) : BDescent C 15 128 := by
  intro v test
  exact tree_bound C inv 15 128 Pruned370Piece36.cert Pruned370Piece36.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨36,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local37 (inv : ∀ n,C (step n)↔C n) : BDescent C 79 256 := by
  intro v test
  exact tree_bound C inv 79 256 Pruned370Piece37.cert Pruned370Piece37.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨37,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local38 (inv : ∀ n,C (step n)↔C n) : BDescent C 207 1024 := by
  intro v test
  exact tree_bound C inv 207 1024 Pruned370Piece38.cert Pruned370Piece38.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨38,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local39 (inv : ∀ n,C (step n)↔C n) : BDescent C 719 1024 := by
  intro v test
  exact tree_bound C inv 719 1024 Pruned370Piece39.cert Pruned370Piece39.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨39,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local40 (inv : ∀ n,C (step n)↔C n) : BDescent C 463 512 := by
  intro v test
  exact tree_bound C inv 463 512 Pruned370Piece40.cert Pruned370Piece40.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨40,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local41 (inv : ∀ n,C (step n)↔C n) : BDescent C 47 128 := by
  intro v test
  exact tree_bound C inv 47 128 Pruned370Piece41.cert Pruned370Piece41.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨41,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local42 (inv : ∀ n,C (step n)↔C n) : BDescent C 111 512 := by
  intro v test
  exact tree_bound C inv 111 512 Pruned370Piece42.cert Pruned370Piece42.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨42,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local43 (inv : ∀ n,C (step n)↔C n) : BDescent C 367 512 := by
  intro v test
  exact tree_bound C inv 367 512 Pruned370Piece43.cert Pruned370Piece43.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨43,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local44 (inv : ∀ n,C (step n)↔C n) : BDescent C 239 1024 := by
  intro v test
  exact tree_bound C inv 239 1024 Pruned370Piece44.cert Pruned370Piece44.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨44,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local45 (inv : ∀ n,C (step n)↔C n) : BDescent C 751 1024 := by
  intro v test
  exact tree_bound C inv 751 1024 Pruned370Piece45.cert Pruned370Piece45.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨45,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local46 (inv : ∀ n,C (step n)↔C n) : BDescent C 495 512 := by
  intro v test
  exact tree_bound C inv 495 512 Pruned370Piece46.cert Pruned370Piece46.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨46,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local47 (inv : ∀ n,C (step n)↔C n) : BDescent C 31 256 := by
  intro v test
  exact tree_bound C inv 31 256 Pruned370Piece47.cert Pruned370Piece47.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨47,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local48 (inv : ∀ n,C (step n)↔C n) : BDescent C 159 256 := by
  intro v test
  exact tree_bound C inv 159 256 Pruned370Piece48.cert Pruned370Piece48.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨48,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local49 (inv : ∀ n,C (step n)↔C n) : BDescent C 95 256 := by
  intro v test
  exact tree_bound C inv 95 256 Pruned370Piece49.cert Pruned370Piece49.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨49,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local50 (inv : ∀ n,C (step n)↔C n) : BDescent C 223 512 := by
  intro v test
  exact tree_bound C inv 223 512 Pruned370Piece50.cert Pruned370Piece50.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨50,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local51 (inv : ∀ n,C (step n)↔C n) : BDescent C 479 1024 := by
  intro v test
  exact tree_bound C inv 479 1024 Pruned370Piece51.cert Pruned370Piece51.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨51,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local52 (inv : ∀ n,C (step n)↔C n) : BDescent C 991 1024 := by
  intro v test
  exact tree_bound C inv 991 1024 Pruned370Piece52.cert Pruned370Piece52.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨52,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local53 (inv : ∀ n,C (step n)↔C n) : BDescent C 63 256 := by
  intro v test
  exact tree_bound C inv 63 256 Pruned370Piece53.cert Pruned370Piece53.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨53,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local54 (inv : ∀ n,C (step n)↔C n) : BDescent C 191 512 := by
  intro v test
  exact tree_bound C inv 191 512 Pruned370Piece54.cert Pruned370Piece54.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨54,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local55 (inv : ∀ n,C (step n)↔C n) : BDescent C 447 512 := by
  intro v test
  exact tree_bound C inv 447 512 Pruned370Piece55.cert Pruned370Piece55.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨55,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local56 (inv : ∀ n,C (step n)↔C n) : BDescent C 127 256 := by
  intro v test
  exact tree_bound C inv 127 256 Pruned370Piece56.cert Pruned370Piece56.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨56,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local57 (inv : ∀ n,C (step n)↔C n) : BDescent C 255 512 := by
  intro v test
  exact tree_bound C inv 255 512 Pruned370Piece57.cert Pruned370Piece57.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨57,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local58 (inv : ∀ n,C (step n)↔C n) : BDescent C 511 1024 := by
  intro v test
  exact tree_bound C inv 511 1024 Pruned370Piece58.cert Pruned370Piece58.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨58,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local59 (inv : ∀ n,C (step n)↔C n) : BDescent C 1023 2048 := by
  intro v test
  exact tree_bound C inv 1023 2048 Pruned370Piece59.cert Pruned370Piece59.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨59,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem local60 (inv : ∀ n,C (step n)↔C n) : BDescent C 2047 2048 := by
  intro v test
  exact tree_bound C inv 2047 2048 Pruned370Piece60.cert Pruned370Piece60.certOK (by decide +kernel) v
    (fun s h H => test s ⟨⟨60,by decide⟩,by simpa only [Pruned370Final.cert] using h⟩ H)
theorem all3 (inv : ∀ n,C (step n)↔C n) : BDescent C 3 4 := (glue_bound C (glue_bound C (local00 C inv) (glue_bound C (local01 C inv) (glue_bound C (glue_bound C (glue_bound C (glue_bound C (local02 C inv) (glue_bound C (local03 C inv) (glue_bound C (local04 C inv) (local05 C inv)))) (local06 C inv)) (glue_bound C (glue_bound C (glue_bound C (glue_bound C (glue_bound C (local07 C inv) (local08 C inv)) (local09 C inv)) (local10 C inv)) (local11 C inv)) (local12 C inv))) (glue_bound C (local13 C inv) (glue_bound C (local14 C inv) (glue_bound C (glue_bound C (glue_bound C (local15 C inv) (local16 C inv)) (local17 C inv)) (local18 C inv))))))) (glue_bound C (glue_bound C (glue_bound C (glue_bound C (local19 C inv) (glue_bound C (glue_bound C (local20 C inv) (glue_bound C (glue_bound C (glue_bound C (local21 C inv) (local22 C inv)) (local23 C inv)) (local24 C inv))) (local25 C inv))) (glue_bound C (glue_bound C (local26 C inv) (glue_bound C (local27 C inv) (local28 C inv))) (glue_bound C (glue_bound C (local29 C inv) (glue_bound C (local30 C inv) (local31 C inv))) (glue_bound C (glue_bound C (local32 C inv) (local33 C inv)) (local34 C inv))))) (local35 C inv)) (glue_bound C (glue_bound C (glue_bound C (local36 C inv) (glue_bound C (local37 C inv) (glue_bound C (glue_bound C (local38 C inv) (local39 C inv)) (local40 C inv)))) (glue_bound C (local41 C inv) (glue_bound C (glue_bound C (local42 C inv) (local43 C inv)) (glue_bound C (glue_bound C (local44 C inv) (local45 C inv)) (local46 C inv))))) (glue_bound C (glue_bound C (glue_bound C (local47 C inv) (local48 C inv)) (glue_bound C (local49 C inv) (glue_bound C (local50 C inv) (glue_bound C (local51 C inv) (local52 C inv))))) (glue_bound C (glue_bound C (local53 C inv) (glue_bound C (local54 C inv) (local55 C inv))) (glue_bound C (local56 C inv) (glue_bound C (local57 C inv) (glue_bound C (local58 C inv) (glue_bound C (local59 C inv) (local60 C inv))))))))))
#print axioms all3
end NexoR370BoundedExtractor
