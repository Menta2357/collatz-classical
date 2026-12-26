import TailAll34Scope
namespace TailP28Uniform
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open P53Balance (newRank weights522)
open A1563P28Chain119 (a c B)
open Base0Direct27 (oddPrefix)
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
private theorem cheaper (p root : Prog) (q : Nat)
    (wt : AutoRank.high weights522 p.a p.d=1) (ba : p.a<root.a) (bd : p.d≤root.d) : newRank (p.at q)<newRank (root.at q) := by
  have p_lt : p.at q<root.at q := Nat.add_lt_add_of_lt_of_le ba (Nat.mul_le_mul_right q bd)
  have hi := AutoRank.upper weights522 p.a p.d q
  rw [wt] at hi
  have hi' := Nat.mul_le_mul_right (2*p.at q+1) hi
  rw [Nat.one_mul] at hi'
  have lo := Nat.mul_le_mul_right (2*root.at q+1) (show 1≤AutoRank.wt weights522 (root.at q) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  unfold newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt hi' (Nat.lt_of_lt_of_le (by omega) lo)
private theorem divisibleB (t h d : Nat) (hh : 3≤h) (hb : B t=2^h*d) : t%8=3 := by
  have pow : 2^h=8*2^(h-3) := by
    change 2^h=2^3*2^(h-3)
    rw [←Nat.pow_add,show 3+(h-3)=h by omega]
  have eq : B t=8*(2^(h-3)*d) := by rw [hb,pow,Nat.mul_assoc]
  have rem : B t%8=0 := by rw [eq,Nat.mul_mod_right]
  unfold B at rem
  omega
theorem branch (t h d : Nat) (hh : 3≤h) (hb : B t=2^h*d)
    (ih : ∀ j, newRank j<newRank (a t) → Transfer j) : Transfer (a t) := by
  let q := t/8
  have tq : t=3+8*q := by have g := divisibleB t h d hh hb; unfold q; omega
  let root : Prog := ⟨1061467675,2147483648⟩
  let j0 : Prog := ⟨35422207,71663616⟩
  let j1 : Prog := ⟨605221628,1224440064⟩
  let j2 : Prog := ⟨18658594,37748736⟩
  have ar : a t=root.at q := by rw [tq]; unfold a root Prog.at; dsimp only; omega
  have cr : c t=(⟨7871601,15925248⟩ : Prog).at q := by rw [tq]; unfold c Prog.at; dsimp only; omega
  have br : B t=(⟨8648,17496⟩ : Prog).at q := by rw [tq]; unfold B Prog.at; dsimp only; omega
  have p0 := ih (j0.at q) (by rw [ar]; exact cheaper j0 root q (by decide +kernel) (by decide) (by decide))
  have p1 := ih (j1.at q) (by rw [ar]; exact cheaper j1 root q (by decide +kernel) (by decide) (by decide))
  have p2 := ih (j2.at q) (by rw [ar]; exact cheaper j2 root q (by decide +kernel) (by decide) (by decide))
  have pc := ih (c t) (by rw [ar,cr]; exact cheaper ⟨7871601,15925248⟩ root q (by decide +kernel) (by decide) (by decide))
  have hd : 0<d := by
    apply Classical.byContradiction
    intro hn
    have dz : d=0 := by omega
    rw [dz,Nat.mul_zero] at hb
    unfold B at hb; omega
  obtain ⟨left,right,src⟩ := A1563P28Chain119.history t h d hd hb
  have xeq : X (j0.at q)=2^(h+12)*(3*d)-1 := by
    have z : X (j0.at q)=3*4096*B t-1 := by
      rw [br]; unfold X j0 Prog.at; dsimp only; omega
    rw [z,hb,Nat.pow_add,show (2^12:Nat)=4096 by decide]
    have he : 3*4096*(2^h*d)=2^h*4096*(3*d) := by ac_rfl
    rw [he]
  intro hx
  have started := (converges_shift (X (a t)) (28+h)).mpr hx
  rw [left.1] at started
  have endeq : 3^(h+12)*(3*d)-1=3^(13+h)*d-1 := by
    rw [←Nat.mul_assoc,←Nat.pow_succ,show (h+12).succ=13+h by omega]
  have cx0 : Converges (X (j0.at q)) := by
    rw [xeq]
    apply (converges_shift _ (h+12)).mp
    rw [(oddPrefix (h+12) (3*d) (by omega)).1,endeq]
    exact started
  have hy0 := p0 cx0
  have m0 := shift_meet (yp j0) 7 (xp j1) 0 (by decide +kernel) q
  rw [yp_at,xp_at] at m0
  have hy1 := p1 (m0 hy0)
  have m1 := shift_meet (yp j1) 8 (xp j2) 22 (by decide +kernel) q
  rw [yp_at,xp_at] at m1
  have hy2 := p2 (m1 hy1)
  have m2 := shift_meet (yp j2) 19 ⟨8648,17496⟩ 0 (by decide +kernel) q
  rw [yp_at,←br] at m2
  have cb := m2 hy2
  have cd := (converges_shift (B t) h).mpr cb
  rw [hb,(A1563P28Chain119.halves h d).1] at cd
  have cx := (converges_shift (X (c t)) (13+h)).mp (by rwa [src.1])
  apply (converges_shift (Y (a t)) 15).mp
  rw [right.1]
  exact pc cx
#print axioms branch
end TailP28Uniform
