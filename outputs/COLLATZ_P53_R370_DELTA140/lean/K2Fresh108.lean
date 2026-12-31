import K2Reserve92
namespace K2Fresh108
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192

def c : Nat := (K2Period.r+K2Period.M)/2
def u (t : Nat) := c+4*K2Period.M*t

theorem unit (t : Nat) : u t%4=1 ∧ 1<u t := by
  have a : c%4=1 := by decide +kernel
  have b : 1<c := by decide +kernel
  unfold u
  rw [Nat.mul_assoc]
  omega

theorem ternary (i t : Nat) (E : 9*i+7=2^5336*u t) : i%531441=396415 := by
  have base : (2:Nat)^5336*c%4782969=3567742 := by decide +kernel
  have step : (2:Nat)^5336*(4*K2Period.M)%4782969=0 := by decide +kernel
  have h : (9*i+7)%4782969=3567742 := by
    rw [E,u,Nat.mul_add,←Nat.mul_assoc ((2:Nat)^5336) (4*K2Period.M) t,
        Nat.add_mod,base,Nat.mul_mod _ t,step]
    simp
  clear E base step
  omega

theorem outside92 (i t : Nat) (E : 9*i+7=2^5336*u t) : ¬NexoRest51.Corridor i := by
  rintro ⟨z,h⟩
  have hi : 5337 ≤ K2Period.m0+K2Period.L*z :=
    Nat.le_trans (by decide +kernel : 5337≤K2Period.m0) (Nat.le_add_right _ _)
  have dv : (2:Nat)^5337 ∣ 9*i+7 := by
    unfold K2Origin112.Root at h
    rw [h]
    exact Nat.pow_dvd_pow _ hi
  rw [E,show (2:Nat)^5337=2^5336*2 from Nat.pow_succ _ _] at dv
  obtain ⟨v,hv⟩ := dv
  rw [Nat.mul_assoc] at hv
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(2:Nat))) hv
  clear E h hi hv
  have odd := (unit t).1
  omega

theorem firstStep (i a : Nat) (E : 9*i+7=2*a) : orbit (X i) 1=a := by
  have xodd : X i%2=1 := by unfold X; omega
  change shortcut (X i)=a
  have H := shortcut_odd xodd
  unfold X at H ⊢
  omega

theorem upperAux (i a : Nat) (E : Y i+1 ≤ a+1) : 9*i+7 < a := by
  unfold Y at E
  omega

theorem lowerRun (i v l : Nat) (E : 9*i+7=2^520*v)
    (hl : l≤520) : orbit (X i) l ≤ 9*i+7 := by
  cases l with
  | zero =>
    clear E
    simp only [orbit,X]
    omega
  | succ l =>
    have first : orbit (X i) 1=2^519*v := by
      apply firstStep
      rw [←Nat.mul_assoc,←Nat.pow_succ']
      exact E
    have low : l≤519 := Nat.le_of_succ_le_succ hl
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le low
    have F : 2^519*v=2^l*(2^d*v) := by rw [←Nat.mul_assoc,←Nat.pow_add,←hd]
    rw [Nat.add_comm l 1,orbit_add,first,F,NexoMersenneTwoBlockBooks.evenRun,E]
    have h : d ≤ 519 := by rw [hd]; exact Nat.le_add_left d l
    exact Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) (Nat.le_succ_of_le h))

theorem greaterRun (i v k : Nat) (E : 9*i+7=2^520*v)
    (hk : k≤520) : 9*i+7 < orbit (Y i) k := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  have hy : Y i+1=2^k*(2^d*(3*v)) := by
    calc
      Y i+1 = 3*(9*i+7) := by unfold Y; ring
      _ = 3*(2^520*v) := congrArg (3*·) E
      _ = 2^k*(2^d*(3*v)) := by
        rw [←Nat.mul_assoc (2^k) (2^d) (3*v),←Nat.pow_add,←hd]
        exact Nat.mul_left_comm _ _ _
  apply upperAux
  rw [R107Adaptive.oddRun k (Y i) (2^d*(3*v)) hy,hy]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) k)

theorem separate (i v l k : Nat) (E : 9*i+7=2^520*v)
    (hl : l≤520) (hk : k≤520) : orbit (X i) l ≠ orbit (Y i) k :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt (lowerRun i v l E hl) (greaterRun i v k E hk))

structure Point where
  idx : Nat
  dy : idx%18889465931478580854784=8395318191768258157681
  tri : idx%531441=396415
  sep : ∀ l k : Nat, l≤520 → k≤520 → orbit (X idx) l ≠ orbit (Y idx) k

def I (z : Point) := z.idx
theorem phase74 (z : Point) : I z%18889465931478580854784=8395318191768258157681 := z.dy
theorem phase (z : Point) : I z%2048=1137 := by have H := phase74 z; omega
theorem mod27 (z : Point) : I z%27=1 := by have H : I z%531441=396415 := z.tri; omega
theorem positive (z : Point) : 0<I z := by have H := phase z; omega
theorem noMeet (z : Point) (l k : Nat) (hl : l≤520) (hk : k≤520) :
    orbit (X (I z)) l ≠ orbit (Y (I z)) k := z.sep l k hl hk
theorem mlarge (_z : Point) : 520≤(520:Nat) := Nat.le_refl _
theorem safe (z : Point) : P53Three.Safe (I z) := by
  have ph := phase z
  have tr := mod27 z
  have hp := positive z
  unfold P53Three.Safe
  refine ⟨hp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega


open NexoMersenneLiveNowV3 (oldLive noGuard1107 noCut85 noAdaptive noNine)
theorem noAdded135 (z : Point) : ¬R107Adaptive.Added135 (I z) := by
  rintro ⟨t,h⟩
  have E := phase74 z
  rw [h] at E
  unfold R107Adaptive.index61 at E
  rw [Nat.add_mod,Nat.mul_mod] at E
  norm_num at E

theorem live (z : Point) : CentralBridge.LiveNow (I z) := by
  have ph := phase z
  have ol := oldLive (Or.inl ph) (safe z)
  refine ⟨⟨⟨ol,noAdded135 z,by omega,by omega,?_⟩,?_,noAdaptive ph⟩,noNine ph⟩
  · unfold Phase829.Removed MultiPhase523.Block
    omega
  · rintro (h|h|h)
    · omega
    · exact noGuard1107 ph h
    · exact noCut85 ph h

set_option maxHeartbeats 3000000 in
theorem affine (z : Point) : ∃ t : Nat, I z = 4311410339683441+2282521714753536*t := by
  have H := phase74 z
  have A : I z % 4294967296 = 1908874353 := by
    rw [← Nat.mod_mod_of_dvd (I z) (by decide : 4294967296 ∣ 18889465931478580854784), H]
  have B : I z % 531441 = 396415 := z.tri
  have H1 : I z ≡ 2028888624929905 [MOD 4294967296] := by
    unfold Nat.ModEq
    rw [A]
  have H2 : I z ≡ 2028888624929905 [MOD 531441] := by
    unfold Nat.ModEq
    rw [B]
  have C : Nat.Coprime 4294967296 531441 := by decide
  have e : I z % 2282521714753536 = 2028888624929905 :=
    (Nat.modEq_and_modEq_iff_modEq_mul C).mp ⟨H1,H2⟩
  have D := Nat.mod_add_div (I z) 2282521714753536
  rw [e] at D
  have L : 8395318191768258157681 ≤ I z := H ▸ Nat.mod_le (I z) 18889465931478580854784
  clear H A B H1 H2 C e
  exact ⟨I z/2282521714753536-1, by omega⟩


namespace CofRecentFresh




open Phase85Unweighted (Prog)
open CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 256

theorem kPhase (v : Nat) : K2Delayed.I v%2048=1925 := by
  unfold K2Delayed.I K2Delayed.A K2Delayed.D
  rw [Nat.add_mod,Nat.mul_mod]
  norm_num

theorem no438 (z : Point) : ¬K2Live438.Added (I z) := by
  rintro ⟨t,h⟩
  have H := phase z
  rw [h] at H
  change K2Delayed.I (R370Live322Sync438.V t)%2048=1137 at H
  rw [kPhase] at H
  contradiction

theorem noComposite (z : Point) : ¬K2Composite.Added (I z) := by
  rintro ⟨_,_,v,r,h,_⟩
  have H := phase z
  rw [h,kPhase] at H
  contradiction

theorem noAsync (z : Point) : ¬R370Async360.Cut (I z) := by
  rintro ⟨_,_,l,k,hl,hk,eq⟩
  exact noMeet z l k (Nat.le_trans hl (Nat.le_trans (by decide : 360≤520) (mlarge z)))
    (Nat.le_trans hk (Nat.le_trans (by decide : 360≤520) (mlarge z))) eq

theorem noGlobal (z : Point) : ¬R370GlobalSync160.Cut (I z) := by
  rintro ⟨_,_,eq⟩
  exact noMeet z 160 160 (Nat.le_trans (by decide : 160≤520) (mlarge z))
    (Nat.le_trans (by decide : 160≤520) (mlarge z)) eq

theorem no149 (z : Point) : ¬R370Cut149.Cut (I z) := by
  rintro ⟨v,h,g⟩
  have E := g.1.1
  rw [←h] at E
  exact noMeet z 149 149 (Nat.le_trans (by decide : 149≤520) (mlarge z))
    (Nat.le_trans (by decide : 149≤520) (mlarge z)) E

theorem no142 (z : Point) : ¬R370Direct142.Cut (I z) := by
  rintro ⟨r,h⟩
  have H := phase z
  rw [h] at H
  unfold R370Direct142.origin R370Direct142.cylinder Prog.at at H
  rw [Nat.add_mod,Nat.mul_mod] at H
  norm_num at H

theorem noBand85 (z : Point) : ¬R370O2Band85.Cut (I z) := by
  rintro ⟨r,h⟩
  have H := phase z
  rw [h,(R370O2Band85.progression r).2.1,Nat.add_mod,Nat.mul_mod] at H
  norm_num at H

theorem noBits86 (z : Point) : ¬R370O2Bits86.Cut (I z) := by
  rintro ⟨r,h⟩
  have H := phase z
  rw [h,(R370O2Bits86.progression r).2.1,Nat.add_mod,Nat.mul_mod] at H
  norm_num at H

theorem noShort232 (z : Point) : ¬R370O2Short232.Cut (I z) := by
  rintro ⟨r,h⟩
  have H := phase z
  rw [h,(R370O2Row232.residues r).1] at H
  contradiction

theorem noTower (z : Point) : ¬R370ShortDelta.Cut (I z) := by
  intro h
  have E := R370O2Short232.towerPhase _ h
  rw [phase] at E
  contradiction

theorem recent (z : Point) : K2Live438.Updated (I z) ↔ R370Direct64SwapDelta.Updated (I z) := by
  unfold K2Live438.Updated K2Live438.Prior K2Composite.Next K2Composite.Old
    R370Async360.Updated R370Async360.Prior R370GlobalSync160.Updated R370GlobalSync160.Prior
    R370Cut149.Updated R370Cut149.Prior R370Direct142.Updated R370Direct142.Prior
    R370O2Band85.Updated R370O2Band85.Prior R370O2Bits86.Updated R370O2Bits86.Prior
    R370O2Short232.Updated R370O2Short232.Prior R370ShortDelta.Updated R370ShortDelta.Prior
  simp only [no438,noComposite,noAsync,noGlobal,no149,no142,noBand85,noBits86,noShort232,noTower,or_false]


end CofRecentFresh


namespace CofMidFresh


open R370Y58Height (a j aPhase jPhase)
open Phase85Unweighted (Prog)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 64

theorem noSwap (z : Point) : ¬R370Direct64SwapDelta.Cut (I z) := by
  rintro ⟨k,hk,h⟩
  have H : 2048 ∣ R370Direct64Tower.F (I z) := by
    change 2^11 ∣ _
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 11≤64*k-1)) h.2.1
  have E := Nat.mod_eq_zero_of_dvd H
  unfold R370Direct64Tower.F R370Direct64Tower.Q R370Direct64Tower.H at E
  rw [Nat.add_mod,Nat.mul_mod,phase] at E
  norm_num at E

theorem noCylinder (z : Point) : ¬R370ApJDirect64Cylinder.Cut (I z) := by
  intro hit
  have H := congrArg (fun x : Nat => x%2048) hit
  change (I z%2^64)%2048=1925 at H
  rw [Nat.mod_mod_of_dvd _ (by decide : 2048 ∣ 2^64),phase] at H
  contradiction

theorem noReverseJ (z : Point) : ¬R370ReverseM5ApJDirect64.Cut (I z) := by
  rintro ⟨n,h⟩
  have H := phase z
  rw [h] at H
  change (j.at (4*R370Y58ReverseM5.r n))%2048=1137 at H
  rw [jPhase] at H
  contradiction

theorem noReverseA (z : Point) : ¬R370Y58ReverseM5.Cut (I z) := by
  rintro ⟨n,h⟩
  have H := phase z
  rw [h] at H
  change (a.at (4*R370Y58ReverseM5.r n))%2048=1137 at H
  rw [aPhase] at H
  contradiction

theorem noAP62 (z : Point) : ¬R370Y58AP62.Cut (I z) := by
  rintro ⟨n,h⟩
  have H := phase z
  rw [h] at H
  change (a.at (4*R370Y58AP62.r n))%2048=1137 at H
  rw [aPhase] at H
  contradiction

theorem mid (z : Point) : K2Live438.Updated (I z) ↔ R370ReserveShiftedSeedActive.Updated (I z) := by
  rw [CofRecentFresh.recent]
  unfold R370Direct64SwapDelta.Updated R370Direct64SwapDelta.Prior
    R370ApJDirect64Cylinder.Updated R370ApJDirect64Cylinder.Prior
    R370ReverseM5ApJDirect64.Updated R370ReverseM5ApJDirect64.Prior
    R370Y58ReverseM5Rebased.Updated R370Y58ReverseM5Rebased.Prior
    R370Y58AP62.Updated
  simp only [noSwap,noCylinder,noReverseJ,noReverseA,noAP62,or_false]


end CofMidFresh


namespace CofRouterScreenV2



open Phase85Unweighted (Prog)
open TerrasClock CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 64

theorem mod3 (z : Point) : I z%3=1 := by
  have H := mod27 z
  omega

theorem noMid (z : Point) : ¬R370MidHeightRouterActive.Cut (I z) := by
  rintro ⟨p,g,v,h⟩
  have E := mod3 z
  rw [h] at E
  obtain ⟨hr,hr2,hu,hu2,ho,ht,hmod,_,_,_,_,_,_,_⟩ := g
  let A := 3^(p.r+1)*p.u
  let B := 3^(p.r+1)*(p.u+216*p.a)
  have a3 : 3≤A := by
    have H : 3≤(3:Nat)^(p.r+1) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (by omega : 1≤p.r+1)
    have H2 := Nat.mul_le_mul_left (3^(p.r+1)) (show 1≤p.u by omega)
    simp only [Nat.mul_one] at H2
    exact Nat.le_trans H H2
  have hA4 : A%4=3 := by
    change (A-3)%8=4 at hmod
    omega
  have eB : B=A+4*(3^(p.r+1)*54*p.a) := by dsimp [A,B]; ring
  have b4 : B%4=3 := by rw [eB,Nat.add_mul_mod_self_left,hA4]
  have b3 : B%3=0 := by
    unfold B
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_mod]
    simp
  have bge : 3≤B := by rw [eB]; omega
  have identity : 4*((B-3)/4)+3=B := by omega
  have base3 : (B-3)/4%3=0 := by omega
  change ((B-3)/4+54*3^(p.r+1)*2^p.b*v)%3=1 at E
  rw [Nat.add_mod,base3] at E
  have hd : (54*3^(p.r+1)*2^p.b*v)%3=0 := by
    rw [show 54*3^(p.r+1)*2^p.b*v=3*(18*3^(p.r+1)*2^p.b*v) by ring]
    simp
  rw [hd] at E
  contradiction

theorem noScale (z : Point) : ¬R370Scale2RouterActive.Cut (I z) := by
  rintro ⟨p,_,r,_,_,v,h⟩
  have E := mod27 z
  rw [h] at E
  unfold NexoR370Scale2Router.O Prog.at at E
  have eq : 27*(p.a+p.d*r)+27*p.d*27*v=27*(p.a+p.d*r+p.d*27*v) := by ring
  rw [eq] at E
  simp at E

theorem no232 (z : Point) : ¬R370232Direct33Active.Cut (I z) := by
  rintro ⟨v,h⟩
  have E := phase z
  rw [h] at E
  unfold NexoR370232Direct33.O Prog.at at E
  rw [Nat.add_mod,Nat.mul_mod] at E
  norm_num at E

theorem screen (z : Point) : K2Live438.Updated (I z) ↔
    R370BurdaQ5.Updated (I z) ∨ R370OddTernaryInverseActive.Cut (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [CofMidFresh.mid]
  unfold R370ReserveShiftedSeedActive.Updated R370ReserveShiftedSeedActive.Prior
    R370MidHeightRouterActive.Updated R370MidHeightRouterActive.Prior
    R370OddTernaryInverseActive.Updated R370OddTernaryInverseActive.Prior
    R370Scale2RouterActive.Updated R370Scale2RouterActive.Prior
    R370232Direct33Active.Updated R370232Direct33Active.Prior
  simp only [noMid,noScale,no232,or_false,or_assoc]

end CofRouterScreenV2

namespace CofTernaryFinite
open NexoMersenneTernaryFinite (a d noMeeting)
theorem noCut (z : Point) : ¬R370OddTernaryInverseActive.Cut (I z) := by
  rintro ⟨p,⟨g,leaf,hx,hy⟩,v,E⟩
  obtain ⟨t,ht⟩ := affine z
  change I z=a+d*t at ht
  have H := NexoOddTernaryNoCut.sourceEq p v g
  rw [←E,ht] at H
  have X := Phase85Unweighted.meet_sound (Phase85Unweighted.xp (NexoOddTernaryInverseRouter.O p)) 4 (Phase85Unweighted.xp (NexoOddTernaryInverseRouter.K p)) (4+p.m) hx v
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at,←E,ht] at X
  obtain ⟨ha,hlt,ho,hb,hb',hq,hq',hm,hm',rat,hc,hc',hco,hsmall,div,hy'⟩ := g
  exact noMeeting p.q p.m p.c t _ hq' hm' hc' ⟨hq,hm,rat,hc,hco⟩ H X
theorem screen (z : Point) : K2Live438.Updated (I z) ↔
    R370BurdaQ5.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [CofRouterScreenV2.screen]
  simp only [noCut,false_or]





end CofTernaryFinite


namespace CofLegacyScreen
open CentralBridge Phase85Unweighted ShadowBurdaRational13


set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem noRow (z : Point) (e : Row) (em : e∈entries) (t : Nat) : I z≠e.root.at t := by
  intro eq
  have P := phase z
  rw [eq, ShadowBurdaRational13NetV2.phase e em t] at P
  have B : entries.all (fun e => decide (e.phase≠1137))=true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp B e em)) P
theorem noQ5 (z : Point) : ¬R370BurdaQ5.Cut (I z) := by
  rintro ⟨e,em,t,u,w,l,eq,_⟩
  exact noRow z e em t eq
theorem noStrictLow (z : Point) : ¬ShadowBurdaRational13StrictLowNet.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact noRow z e em t eq
theorem no127 (z : Point) : ¬BurdaStrict127Delta.Added (I z) := by
  rintro ⟨⟨_,_,t,u,w,eq,_⟩,_,_⟩
  have P := phase z
  rw [eq,ShadowBurdaRational13NetV2.phase _ ShadowBurdaRational13Strict.row127_mem t] at P
  contradiction
theorem no63 (z : Point) : ¬R370Anchor7Height63.Cut (I z) := by
  rintro ⟨v,k,eq,_⟩
  have P := phase z
  rw [eq] at P
  simp only [NexoAnchor7Height.O,NexoPhase1021Gap15Direct.O,Prog.at] at P
  omega
theorem no69 (z : Point) : ¬R370Anchor7Height69.Cut (I z) := by
  rintro ⟨v,k,eq,_⟩
  have P := phase z
  rw [eq] at P
  simp only [NexoAnchor7Height.O,NexoPhase1021Gap15Direct.O,Prog.at] at P
  omega
theorem no94 (z : Point) : ¬R370Anchor7H94.Cut (I z) := by
  rintro ⟨v,eq⟩
  have P := phase z
  rw [eq] at P
  simp only [NexoAnchor7H94.O94,Prog.at] at P
  omega
theorem no7046 (z : Point) : ¬R370Y58_7046.Cut (I z) := by
  rintro ⟨h,r,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem no1414 (z : Point) : ¬R370Y58Return1414.Cut (I z) := by
  rintro ⟨h,l,r,k,_,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem noResidue6 (z : Point) : ¬R370Y58Residue6.Cut (I z) := by
  rintro ⟨h,r,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem screen (z : Point) : K2Live438.Updated (I z) ↔
    R370Y58ComplementRebase.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [CofTernaryFinite.screen]
  unfold R370BurdaQ5.Updated R370BurdaQ5.Prior R370BurdaStrictJoint.Updated R370BurdaStrictJoint.Prior R370BurdaStrictJoint.Cut
    R370Anchor7Height63.Updated R370Anchor7Height63.Prior R370Anchor7Height69.Updated R370Anchor7Height69.Prior
    R370Anchor7H94.Updated R370Anchor7H94.Prior R370Y58_7046.Updated R370Y58Return1414.Updated R370Y58Residue6.Updated
  simp only [noQ5,noStrictLow,no127,no63,no69,no94,no7046,no1414,noResidue6,or_false,or_self]
theorem noComplement (z : Point) : ¬R370Y58ComplementRebase.Cut (I z) := by
  rintro ⟨h,r,k,_,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem noPrincipal (z : Point) : ¬Gap3PrincipalAfterHeight.Added (I z) := by
  intro hit
  have H := R370Y58ComplementRebase.supportResidue _ hit.1
  have P := phase z
  omega
theorem noHeight (z : Point) : ¬R370Y58HeightActive.Cut (I z) := by
  rintro ⟨h,r,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem no106 (z : Point) : ¬Job106Phase1021Gap3HeightDelta.Added (I z) := by
  intro hit
  obtain ⟨v,a,k,b,h,m,n,eq,_⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [NexoPhase1021Gap15Direct.O,Prog.at] at P
  omega
theorem no105 (z : Point) : ¬Job105Phase1021Gap3ProjectionDelta.Added (I z) := by
  intro hit
  obtain ⟨v,k,h,m,b,eq,_⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [NexoPhase1021Gap15Direct.O,Prog.at] at P
  omega
theorem no232 (z : Point) : ¬R370Y58232.Cut (I z) := by
  rintro ⟨t,eq⟩
  have P := mod27 z
  rw [eq,R370Y58232Active.row232] at P
  omega
theorem no58 (z : Point) : ¬R370Y58.Cut (I z) := by
  rintro ⟨t,eq⟩
  have P := mod27 z
  rw [eq] at P
  simp only [R370Y58.a,Prog.at] at P
  omega
theorem screen2 (z : Point) : K2Live438.Updated (I z) ↔
    Job104Phase1021Gap15EvenDelta.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [screen]
  unfold R370Y58ComplementRebase.Updated R370Y58ComplementRebase.Prior Gap3PrincipalAfterHeight.Updated Gap3PrincipalAfterHeight.Prior
    R370Y58HeightActive.Updated R370Y58HeightActive.Prior R370Y58232.Updated R370Y58232Active.Prior R370Y58.Updated R370Y58Job106.Prior Job106Phase1021Gap3HeightDelta.Updated Job105Phase1021Gap3ProjectionDelta.Updated
  simp only [noComplement,noPrincipal,noHeight,no232,no58,no106,no105,or_false]



end CofLegacyScreen


namespace CofLegacyJobs
open Phase85Unweighted


set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem no104 (z : Point) : ¬Job104Phase1021Gap15EvenDelta.Added (I z) := by
  intro hit
  obtain ⟨v,a,b,q,eq,_⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [NexoPhase1021Gap15Direct.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no103 (z : Point) : ¬Job103Phase1021Gap15Delta.Added (I z) := by
  intro hit
  obtain ⟨v,a,b,q,eq,_⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [NexoPhase1021Gap15Direct.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no102 (z : Point) : ¬Job102Phase1021SignedGap6Delta.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job102Phase1021SignedGap6Delta.origin,NexoPhase1021SignedGap6Direct.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no101 (z : Point) : ¬Job101Phase1021Shadow39Delta.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job101Phase1021Shadow39Delta.origin,NexoPhase1021Shadow39.Whole,Nat.mul_assoc] at P
  omega
theorem no100 (z : Point) : ¬Job100Phase1021Gap6Delta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job100Phase1021Gap6Delta.origin,NexoPhase1021Gap6Direct.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no99 (z : Point) : ¬Job99WholeEvenRest28Delta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job99WholeEvenRest28Delta1021.origin,NexoEvenRest28Uniform.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no98 (z : Point) : ¬Job98WholeOddRest28Delta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job98WholeOddRest28Delta1021.origin,NexoWholeOddRest28.root,NexoShared29Bank.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no95 (z : Point) : ¬Job95PaletteHistory63Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job95PaletteHistory63Delta1021.origin,NexoPaletteHistoricalBridge63Variable.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no94 (z : Point) : ¬Job94PaletteChainDelta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job94PaletteChainDelta1021.origin,NexoPaletteChainBank.lift,NexoPaletteChainBank.O,NexoShared29Bank.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no93 (z : Point) : ¬Job93Shared29BankDelta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job93Shared29BankDelta1021.origin,NexoShared29Bank.lift,NexoShared29Bank.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no92 (z : Point) : ¬Job92Shared14BankDelta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job92Shared14BankDelta1021.origin,NexoShared14Bank.lift,NexoShared14Bank.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no90 (z : Point) : ¬Job90OddRest28Anchor33Delta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job90OddRest28Anchor33Delta1021.origin,NexoOddRest28Anchor33.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no97 (z : Point) : ¬Job97UniformIx2TripleDelta1021.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨g,gm,v,eq⟩ | ⟨g,gm,v,eq⟩
  · have P := phase z
    rw [eq] at P
    simp only [Job97UniformIx2TripleDelta1021.origin,NexoUniformIx2Bridge.O,NexoUniformIx2Bridge.lift,Prog.at,Nat.mul_assoc] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [Job97UniformIx2TripleDelta1021.originT,NexoPaletteTripleCommonBank.O,NexoPaletteTripleCommonBank.lift,Prog.at,Nat.mul_assoc] at P
    omega
theorem no96 (z : Point) : ¬Job96PaletteGuardedIx2Delta1021.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨v,eq⟩ | ⟨v,eq⟩ <;>
    have P := phase z <;> rw [eq] at P <;>
    simp only [Job96PaletteGuardedIx2Delta1021.origin,NexoPaletteGuardedIx2Bank.O,Prog.at,Nat.mul_assoc] at P <;> omega
theorem no91 (z : Point) : ¬Job91OddRest28W23Delta1021.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨v,eq⟩ | ⟨v,eq⟩
  · have P := phase z
    rw [eq] at P
    simp only [Job91OddRest28W23Delta1021.origin2,NexoOddRest28AnchorW2.O,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [Job91OddRest28W23Delta1021.origin3,NexoOddRest28AnchorW3.O,Prog.at] at P
    omega
theorem screen (z : Point) : K2Live438.Updated (I z) ↔ Job89AnchorX50Inv3MaxDelta1021.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [CofLegacyScreen.screen2]
  unfold Job104Phase1021Gap15EvenDelta.Updated Job103Phase1021Gap15Delta.Updated Job102Phase1021SignedGap6Delta.Updated Job101Phase1021Shadow39Delta.Updated Job100Phase1021Gap6Delta.Updated Job99WholeEvenRest28Delta1021.Updated Job98WholeOddRest28Delta1021.Updated Job97UniformIx2TripleDelta1021.Updated Job96PaletteGuardedIx2Delta1021.Updated Job95PaletteHistory63Delta1021.Updated Job94PaletteChainDelta1021.Updated Job93Shared29BankDelta1021.Updated Job92Shared14BankDelta1021.Updated Job91OddRest28W23Delta1021.Updated Job90OddRest28Anchor33Delta1021.Updated
  simp only [no104,no103,no102,no101,no100,no99,no98,no97,no96,no95,no94,no93,no92,no91,no90,or_false]
theorem noQ19 (z : Point)(t : Nat) : I z≠Q19Second.org t := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [Q19Second.org,Q19Mask.org,Rest28Shadow34.a,Rest28Shadow34.ad] at P
  omega
theorem no167 (z : Point)(t : Nat) : I z≠K16Q64.A.at t := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem no89 (z : Point) : ¬Job89AnchorX50Inv3MaxDelta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job89AnchorX50Inv3MaxDelta1021.origin,NexoAnchorX50Inv3Max.O,Prog.at] at P
  omega
theorem no88 (z : Point) : ¬Job88Early75MaxDelta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job88Early75MaxDelta1021.origin,NexoJob87Early75Max.O,Prog.at] at P
  omega
theorem no87 (z : Point) : ¬Job87EarlyAnchor75Delta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job87EarlyAnchor75Delta1021.origin,NexoJob86EarlyAnchor75.O,Prog.at] at P
  omega
theorem no86 (z : Point) : ¬Job86V83FiveDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no85 (z : Point) : ¬Job85V82SevenDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no84 (z : Point) : ¬Job84V81ReverseDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no83 (z : Point) : ¬Job83V80MinusDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no82 (z : Point) : ¬Job82V79HeightDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no81 (z : Point) : ¬Job81V78GapTwoDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no80 (z : Point) : ¬Job80V77UnionDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no79 (z : Point) : ¬Job79V76WideDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no78 (z : Point) : ¬Job78V75DirectDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no77 (z : Point) : ¬Job77V73DirectDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no76 (z : Point) : ¬Job76RedV52Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no75 (z : Point) : ¬Job75RedV51Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no74 (z : Point) : ¬Job74RedV50Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no73 (z : Point) : ¬Job73RedV49Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no72 (z : Point) : ¬Job72RedV48Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no71 (z : Point) : ¬Job71RedV47JointDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no70 (z : Point) : ¬Job70RedV47Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no69 (z : Point) : ¬Job69RedRecutDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no68 (z : Point) : ¬Job68RedV45Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no67 (z : Point) : ¬Job67RationalHeightDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no66 (z : Point) : ¬Job66RedV44Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no65 (z : Point) : ¬Job65H9RationalDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no64 (z : Point) : ¬Job64RedV43Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no63 (z : Point) : ¬Job63ThreeEvenOddDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no62 (z : Point) : ¬Job62ThreeEvenDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no61 (z : Point) : ¬Job61RedV41Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no60 (z : Point) : ¬Job60ExtraEvenDelta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no59 (z : Point) : ¬Job59Run2Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no58 (z : Point) : ¬Job58Gap8Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no57 (z : Point) : ¬Job57Gap14Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no56 (z : Point) : ¬Job56Gap47Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,c,cm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no55 (z : Point) : ¬Job55Gap54Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no54 (z : Point) : ¬Job54Offset17Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no53 (z : Point) : ¬Job53T45Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no51 (z : Point) : ¬Job51AllDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no50 (z : Point) : ¬Job50ExceptTwoDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no49 (z : Point) : ¬Job49CommonHistoricDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no48 (z : Point) : ¬Job48CommonDeepDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no47 (z : Point) : ¬Job47Common75Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no46 (z : Point) : ¬Job46Red19Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no45 (z : Point) : ¬Job45CommonLow167Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no44 (z : Point) : ¬Job44Low43Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no43 (z : Point) : ¬Job43MixedEven167Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no42 (z : Point) : ¬Job42HighShadow167H9Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no41 (z : Point) : ¬Job41HighShadow9Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no40 (z : Point) : ¬Job40HighShadow13Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no39 (z : Point) : ¬Job39HighShadowDelta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨w,eq⟩ | ⟨w,eq⟩
  · exact no167 z _ eq
  · exact noQ19 z _ eq
theorem no38 (z : Point) : ¬Job38Positive2Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨w,eq⟩ | ⟨w,eq⟩
  · exact no167 z _ eq
  · exact noQ19 z _ eq
theorem no37 (z : Point) : ¬Job37CrossCycleChain229Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem screen2 (z : Point) : K2Live438.Updated (I z) ↔ Job34to36CrossCycleDelta.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [screen]
  unfold Job89AnchorX50Inv3MaxDelta1021.Updated Job88Early75MaxDelta1021.Updated Job87EarlyAnchor75Delta1021.Updated Job86V83FiveDelta1021.Updated Job85V82SevenDelta1021.Updated Job84V81ReverseDelta1021.Updated Job83V80MinusDelta1021.Updated Job82V79HeightDelta1021.Updated Job81V78GapTwoDelta1021.Updated Job80V77UnionDelta1021.Updated Job79V76WideDelta1021.Updated Job78V75DirectDelta1021.Updated Job77V73DirectDelta1021.Updated Job76RedV52Delta1021.Updated Job75RedV51Delta1021.Updated Job74RedV50Delta1021.Updated Job73RedV49Delta1021.Updated Job72RedV48Delta1021.Updated Job71RedV47JointDelta1021.Updated Job70RedV47Delta1021.Updated Job69RedRecutDelta1021.Updated Job68RedV45Delta1021.Updated Job67RationalHeightDelta.Updated Job66RedV44Delta1021.Updated Job65H9RationalDelta.Updated Job64RedV43Delta1021.Updated Job63ThreeEvenOddDelta1021.Updated Job62ThreeEvenDelta1021.Updated Job61RedV41Delta1021.Updated Job60ExtraEvenDelta1021.Updated Job59Run2Delta1021.Updated Job58Gap8Delta1021.Updated Job57Gap14Delta1021.Updated Job56Gap47Delta1021.Updated Job55Gap54Delta1021.Updated Job54Offset17Delta1021.Updated Job53T45Delta1021.Updated Job51AllDelta.Updated Job50ExceptTwoDelta.Updated Job49CommonHistoricDelta.Updated Job48CommonDeepDelta.Updated Job47Common75Delta.Updated Job46Red19Delta.Updated Job45CommonLow167Delta.Updated Job44Low43Delta.Updated Job43MixedEven167Delta.Updated Job42HighShadow167H9Delta.Updated Job41HighShadow9Delta.Updated Job40HighShadow13Delta.Updated Job39HighShadowDelta.Updated Job38Positive2Delta.Updated Job37CrossCycleChain229Delta.Updated
  simp only [no89,no88,no87,no86,no85,no84,no83,no82,no81,no80,no79,no78,no77,no76,no75,no74,no73,no72,no71,no70,no69,no68,no67,no66,no65,no64,no63,no62,no61,no60,no59,no58,no57,no56,no55,no54,no53,no51,no50,no49,no48,no47,no46,no45,no44,no43,no42,no41,no40,no39,no38,no37,or_false]
theorem no34 (z : Point) : ¬Job34to36CrossCycleDelta.Added (I z) := by
  intro hit
  obtain ⟨q,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no33 (z : Point) : ¬Job33Charge20EndpointsDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no32 (z : Point) : ¬Job32Shadow17BridgeDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no31 (z : Point) : ¬Job31R39ShadowSourceDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no30 (z : Point) : ¬Job30R39TerminalBankDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no29 (z : Point) : ¬Job29R39AdjacentDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no28 (z : Point) : ¬Job28AstraBankDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no27 (z : Point) : ¬Job27Wide64Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no26 (z : Point) : ¬Job26Gap6OddInverseDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no25 (z : Point) : ¬Job25Chain83Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no24 (z : Point) : ¬Job24Gap6DirectDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no22 (z : Point) : ¬Job22Wide198Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no21 (z : Point) : ¬Job21Wide145Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no20 (z : Point) : ¬Job20H200Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem screen3 (z : Point) : K2Live438.Updated (I z) ↔ Independent469Delta.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [screen2]
  unfold Job34to36CrossCycleDelta.Updated Job33Charge20EndpointsDelta.Updated Job32Shadow17BridgeDelta.Updated Job31R39ShadowSourceDelta.Updated Job30R39TerminalBankDelta.Updated Job29R39AdjacentDelta.Updated Job28AstraBankDelta.Updated Job27Wide64Delta.Updated Job26Gap6OddInverseDelta.Updated Job25Chain83Delta.Updated Job24Gap6DirectDelta.Updated Job22Wide198Delta.Updated Job21Wide145Delta.Updated Job20H200Delta.Updated
  simp only [no34,no33,no32,no31,no30,no29,no28,no27,no26,no25,no24,no22,no21,no20,or_false]



end CofLegacyJobs


namespace CofLegacyBanks
open Phase85Unweighted


set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem noRefined (z : Point)(r m w : Nat) : I z≠(CrossInverse1175RefinedV3.root r m).at w := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [CrossInverse1175RefinedV3.root,Prog.at,Nat.mul_assoc] at P
  omega
theorem noGeneric (z : Point)(r w : Nat) : I z≠(CrossInverse1175GenericTwoLeavesV2.root r).at w := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [CrossInverse1175GenericTwoLeavesV2.root,Prog.at,Nat.mul_assoc] at P
  omega
theorem noDyadic (z : Point) (r : ShadowBurdaDyadicAdjacent.Row) (rm : r∈ShadowBurdaDyadicAdjacent.entries) (t : Nat) : I z≠r.e.root.at t := by
  intro eq
  have P := phase z
  rw [eq,ShadowBurdaDyadicAdjacentNet.phase r rm t] at P
  have B : ShadowBurdaDyadicAdjacent.entries.all (fun r => decide (r.e.root.a≠1137))=true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp B r rm)) P
theorem noBank0 (z : Point) : ¬Independent469Delta.Added (I z) := by
  intro hit
  obtain ⟨x,xm,w,eq⟩ := hit.1
  exact noRefined z _ _ _ eq
theorem noBank1 (z : Point) : ¬CommonCore238Delta.Added (I z) := by
  intro hit
  obtain ⟨x,xm,w,eq⟩ := hit.1
  exact noRefined z _ _ _ eq
theorem noBank2 (z : Point) : ¬Refined201240Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨x,xm,w,eq⟩ | ⟨w,eq⟩ <;> exact noRefined z _ _ _ eq
theorem noBank3 (z : Point) : ¬Signature340Delta.Added (I z) := by
  intro hit
  obtain ⟨x,xm,w,eq⟩ := hit.1
  exact noGeneric z _ _ eq
theorem noBank4 (z : Point) : ¬Bank108Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨x,xm,w,eq⟩ | ⟨x,xm,w,eq⟩ <;> exact noGeneric z _ _ eq
theorem noBank5 (z : Point) : ¬Holdout81Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [CrossInverse1175Holdout81.root,Prog.at] at P
  omega
theorem noBank6 (z : Point) : ¬CrossInverseR5FullDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [CrossInverseR5TwoLeavesV2.root,Prog.at] at P
  omega
theorem noBank7 (z : Point) : ¬CrossInverseR1R5Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨w,eq⟩ | ⟨w,h,b,_,_,eq⟩
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R1Final.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [Shadow1175Cut19BarrierV2.root,Prog.at,Nat.mul_assoc] at P
    omega
theorem noBank8 (z : Point) : ¬CrossInverseV8Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩
  · have P := phase z
    rw [eq] at P
    simp only [DifferenceFourCrossInverse27V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R2V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R3V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R4V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R6V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R7V2.root,Prog.at] at P
    omega
theorem noBank9 (z : Point) : ¬CrossInverse31Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Nine1175CrossInverse31V3.root,Prog.at] at P
  omega
theorem screen (z : Point) : K2Live438.Updated (I z) ↔ SignedUniversalDelta.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [CofLegacyJobs.screen3]
  unfold Independent469Delta.Updated CommonCore238Delta.Updated Refined201240Delta.Updated Signature340Delta.Updated Bank108Delta.Updated Holdout81Delta.Updated CrossInverseR5FullDelta.Updated CrossInverseR1R5Delta.Updated CrossInverseV8Delta.Updated CrossInverse31Delta.Updated
  simp only [noBank0,noBank1,noBank2,noBank3,noBank4,noBank5,noBank6,noBank7,noBank8,noBank9,or_false]
theorem noD0 (z : Point) : ¬SignedRationalUniversalDirectNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,n,h,b,d,l,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD1 (z : Point) : ¬FacundoSignedRationalGapZeroNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,n,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD2 (z : Point) : ¬ShadowBurdaDyadicSignedBridge19AdaptiveNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,n,k,d,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD3 (z : Point) : ¬ShadowBurdaDyadicMod3Net.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD4 (z : Point) : ¬ShadowBurdaDyadicMod16ThreeNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD5 (z : Point) : ¬ShadowBurdaDyadicEvenReturnNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,v,k,d,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD6 (z : Point) : ¬ShadowBurdaDyadicMod1NetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD7 (z : Point) : ¬ShadowBurdaDyadicInverseWholeNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,p,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD8 (z : Point) : ¬ShadowBurdaDyadicInverseNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,p,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD9 (z : Point) : ¬ShadowBurdaDyadicGapMeetNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,p,k,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD10 (z : Point) : ¬ShadowBurdaDyadicGapNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,p,k,c,q,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD11 (z : Point) : ¬ShadowBurdaDyadicGapEvenNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,p,k,c,q,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD12 (z : Point) : ¬ShadowBurdaDyadicQuadOddNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,u,v,w,z,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD13 (z : Point) : ¬ShadowBurdaDyadicQuadOddNegativeNetV4.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,u,v,w,z,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD14 (z : Point) : ¬ShadowBurdaDyadicTripleOddNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,b,d,u,v,w,t,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD15 (z : Point) : ¬ShadowBurdaDyadicTripleOddNegativeNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,b,d,u,v,w,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD16 (z : Point) : ¬ShadowBurdaDyadicMultiOddNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,b,u,v,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD17 (z : Point) : ¬ShadowBurdaDyadicMultiOddNegativeNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,b,u,v,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD18 (z : Point) : ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,p,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD19 (z : Point) : ¬ShadowBurdaDyadicOddOneNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,t,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD20 (z : Point) : ¬ShadowBurdaDyadicSingleOddNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD21 (z : Point) : ¬ShadowBurdaDyadicEvenNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD22 (z : Point) : ¬ShadowBurdaDyadicOddNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD23 (z : Point) : ¬ShadowBurdaDyadicAdjacentNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,p,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noSigned (z : Point) : ¬ShadowBurdaDyadicSignedBridge19Net.Guard (I z) := by
  rintro ⟨w,eq⟩
  have P := phase z
  rw [eq] at P
  simp only [ShadowBurdaDyadicSignedBridge19V2.root,Prog.at] at P
  omega
theorem noIndex (z : Point)(w : Nat) : I z≠Forward1175V146Delta.index w := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [Forward1175V146Delta.index,Forward1175ThreeDelta.a] at P
  omega
theorem noOrigin (z : Point)(w : Nat) : I z≠Q8TripleDelta.origin w := noIndex z _
theorem noQ128 (z : Point) : ¬WholeQ128Delta.Q128Cut (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ64 (z : Point) : ¬Q64Gap4Delta.Added (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ32 (z : Point) : ¬Q32Gap4Delta.Added (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ16 (z : Point) : ¬Q16EdgeDelta.Added (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ8 (z : Point) : ¬Q8TripleDelta.Q8Cut (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ4 (z : Point) : ¬Q4EvenEndDelta.Q4Cut (I z) := by
  rintro ⟨n,eq⟩
  exact noIndex z _ eq
theorem noMerge (z : Point) : ¬MergeDyadicDelta.MergeCut (I z) := by
  rintro ⟨n,_,eq⟩
  exact noIndex z _ eq
theorem noOdd (z : Point) : ¬OddAllDyadicDelta.OddCut (I z) := by
  rintro ⟨n,_,eq⟩
  exact noIndex z _ eq
theorem screen2 (z : Point) : K2Live438.Updated (I z) ↔ BurdaDirectLowDelta.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [screen]
  unfold SignedUniversalDelta.Updated FacundoGapZeroDelta.Updated SignedBridge19AdaptiveDelta.Updated SignedBridge19Delta.Updated Mod3Mod16Delta.Updated EvenReturnMod1Delta.Updated WholeQ128Delta.Updated DyadicInverseDelta.Updated Q64Gap4Delta.Updated Q32Gap4Delta.Updated GapMeetDelta.Updated GapBothDelta.Updated Q16EdgeDelta.Updated QuadOddBothDelta.Updated Q8TripleDelta.Updated MultiOddBothDelta.Updated Q4EvenEndDelta.Updated MergeDyadicDelta.Updated DyadicEvenOddDelta.Updated OddAllDyadicDelta.Updated
  simp only [SignedUniversalDelta.Added,FacundoGapZeroDelta.Added,SignedBridge19AdaptiveDelta.Added,SignedBridge19Delta.Added,Mod3Mod16Delta.Added,EvenReturnMod1Delta.Added,WholeQ128Delta.Added,DyadicInverseDelta.Added,GapMeetDelta.Added,GapBothDelta.Added,QuadOddBothDelta.Added,Q8TripleDelta.Added,MultiOddBothDelta.Added,Q4EvenEndDelta.Added,MergeDyadicDelta.Added,DyadicEvenOddDelta.Added,OddAllDyadicDelta.Added,WholeQ128Delta.WholeCut,Q8TripleDelta.TripleCut,MergeDyadicDelta.DyadicCut,noD0,noD1,noD2,noD3,noD4,noD5,noD6,noD7,noD8,noD9,noD10,noD11,noD12,noD13,noD14,noD15,noD16,noD17,noD18,noD19,noD20,noD21,noD22,noD23,noSigned,noQ128,noQ64,noQ32,noQ16,noQ8,noQ4,noMerge,noOdd,or_false,false_or]


end CofLegacyBanks


namespace CofLegacyBase
open Phase85Unweighted


open CofLegacyBanks (noIndex)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem noForward (z : Point)(u : Nat) : I z≠Forward1175ThreeDelta.a u := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [Forward1175ThreeDelta.a] at P
  omega
theorem noAdjacent (z : Point) (e : ShadowBurdaGenericGroup.Entry) (em : e∈ShadowBurdaAdjacentAdaptiveV3.entries) (t : Nat) : I z≠e.root.at t := by
  intro eq
  have P := phase z
  rw [eq] at P
  have B : ShadowBurdaAdjacentAdaptiveV3.entries.all (fun e => decide (e.root.a<2048 ∧ e.root.a≠1137 ∧ e.root.d=2048))=true := by decide +kernel
  obtain ⟨hl,ne,hd⟩ := of_decide_eq_true (List.all_eq_true.mp B e em)
  unfold Prog.at at P
  rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at P
  exact ne P
theorem noThree (z : Point) : ¬ShadowBurdaThreeBank.Guard (I z) := by
  rintro ⟨_,_,b,bm,e,em,r,rm,w,eq⟩
  have B : ShadowBurdaThreeBank.banks.all (fun b => (ShadowBurdaThreeBank.safeEntries b).all (fun e => decide (e.root.a<2048 ∧ e.root.a≠1137 ∧ e.root.d=2048)))=true := by decide +kernel
  obtain ⟨hl,ne,hd⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp B b bm) e em)
  have P := phase z
  rw [eq] at P
  unfold ShadowBurdaGenericCheck.cylinder Prog.at at P
  rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at P
  exact ne P
theorem noAdj (z : Point) : ¬ShadowBurdaAdjacentAdaptiveV3.Guard (I z) := by
  rintro ⟨_,_,e,em,t,p,h,c,eq,_⟩
  exact noAdjacent z e em t eq
theorem noEven (z : Point) : ¬ShadowBurdaAdjacentEvenV2.Guard (I z) := by
  rintro ⟨_,_,e,em,t,h,b,eq,_⟩
  exact noAdjacent z e em t eq
theorem noR0 (z : Point) : ¬ShadowBurdaDirectLowV2.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noR1 (z : Point) : ¬ShadowBurdaRational13LowNetV2.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noR2 (z : Point) : ¬ShadowBurdaRational13CheapNet.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noR3 (z : Point) : ¬ShadowBurdaRational13HistoricalNet.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noR4 (z : Point) : ¬ShadowBurdaRational13NetV2.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noF0 (z : Point) : ¬Nine1175Odd1Delta.Added (I z) := by
  rintro ⟨n,eq⟩
  exact noIndex z _ eq
theorem noF1 (z : Point) : ¬Nine1175EvenDelta.Added (I z) := by
  rintro ⟨k,_,_,_,eq⟩
  exact noIndex z _ eq
theorem noF2 (z : Point) : ¬Nine1175ReverseDelta.Added (I z) := by
  rintro ⟨k,_,eq⟩
  exact noIndex z _ eq
theorem noF3 (z : Point) : ¬Nine1175TableDelta.Added (I z) := by
  rintro ⟨k,_,eq⟩
  exact noIndex z _ eq
theorem noF4 (z : Point) : ¬Nine1175HighDelta.Added (I z) := by
  rintro ⟨k,h,b,_,_,_,eq⟩
  exact noIndex z _ eq
theorem noF5 (z : Point) : ¬Nine1175H8Delta.Added (I z) := by
  rintro ⟨t,eq⟩
  exact noIndex z _ eq
theorem noF6 (z : Point) : ¬Forward1175InverseNineDelta.Added (I z) := by
  rintro ⟨k,_,_,eq⟩
  exact noIndex z _ eq
theorem noF7 (z : Point) : ¬Forward1175DifferenceFourMinusDelta.Added (I z) := by
  rintro ⟨w,_,_,eq⟩
  exact noIndex z _ eq
theorem noF8 (z : Point) : ¬Forward1175DifferenceFourAdaptiveDelta.Added (I z) := by
  rintro ⟨w,_,eq⟩
  exact noIndex z _ eq
theorem noF9 (z : Point) : ¬Forward1175DifferenceFourSelectorDelta.Added (I z) := by
  rintro ⟨w,_,_,eq⟩
  exact noIndex z _ eq
theorem noF10 (z : Point) : ¬Forward1175V80Delta.Added (I z) := by
  rintro ⟨v,_,eq⟩
  exact noIndex z _ eq
theorem noF11 (z : Point) : ¬Forward1175V146Delta.Added (I z) := by
  rintro ⟨v,_,eq⟩
  exact noIndex z _ eq
theorem noF12 (z : Point) : ¬Forward1175T24Delta.Added (I z) := by
  rintro ⟨t,_,eq⟩
  exact noForward z _ eq
theorem noF13 (z : Point) : ¬Forward1175NeighborDelta.Added (I z) := by
  rintro ⟨u,_,eq⟩
  exact noForward z _ eq
theorem noF14 (z : Point) : ¬Forward1175ThreeDelta.Added (I z) := by
  rintro ⟨u,_,eq⟩
  exact noForward z _ eq
theorem noPoint (z : Point) : ¬Forward1175PointDelta.Added (I z) := by
  intro eq
  have P := phase z
  change I z=49448809036951 at eq
  rw [eq] at P
  contradiction
theorem no471 (z : Point) : ¬ForwardDyadic471Delta.Added (I z) := by
  rintro ⟨u,_,_,_,eq⟩
  have P := phase z
  rw [eq] at P
  simp only [ForwardDyadic471Delta.a] at P
  omega
theorem noComplement (z : Point) : ¬ForwardDyadicComplementDelta.Added (I z) := by
  intro hit
  rcases hit with ⟨u,_,_,eq⟩ | ⟨u,_,_,eq⟩ <;> have P := phase z <;> rw [eq] at P <;> omega
theorem noDyadic (z : Point) : ¬ForwardDyadicDelta.Added (I z) := by
  intro hit
  rcases hit with ⟨u,_,_,eq⟩ | ⟨u,_,eq⟩ <;> have P := phase z <;> rw [eq] at P <;> omega
theorem noOld471 (z : Point) : ¬Forward471Delta.Added (I z) := by
  rintro ⟨u,eq⟩
  have P := phase z
  rw [eq] at P
  simp only [Forward471Delta.a] at P
  omega
theorem noOld1037 (z : Point) : ¬Forward1037Delta.Added (I z) := by
  rintro ⟨u,eq⟩
  have P := phase z
  rw [eq] at P
  omega
theorem screen (z : Point) : K2Live438.Updated (I z) ↔ CompressionDelta.Updated (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [CofLegacyBanks.screen2]
  unfold BurdaDirectLowDelta.Updated Nine1175Odd1Delta.Updated Nine1175EvenDelta.Updated Nine1175ReverseDelta.Updated Nine1175TableDelta.Updated Nine1175HighDelta.Updated BurdaLow13Delta.Updated BurdaCheap13Delta.Updated BurdaHistorical13Delta.Updated BurdaRational13Delta.Updated Nine1175H8Delta.Updated BurdaAdjacentEvenDelta.Updated Forward1175InverseNineDelta.Updated BurdaAdjacentDelta.Updated Forward1175DifferenceFourMinusDelta.Updated Forward1175DifferenceFourAdaptiveDelta.Updated BurdaThreeDelta.Updated Forward1175DifferenceFourSelectorDelta.Updated Forward1175V80Delta.Updated Forward1175PointDelta.Updated Forward1175V146Delta.Updated Forward1175T24Delta.Updated Forward1175NeighborDelta.Updated Forward1175ThreeDelta.Updated ForwardDyadic471Delta.Updated ForwardDyadicComplementDelta.Updated ForwardDyadicDelta.Updated Forward471Delta.Updated Forward1037Delta.Updated
  simp only [BurdaDirectLowDelta.Added,BurdaLow13Delta.Added,BurdaCheap13Delta.Added,BurdaHistorical13Delta.Added,BurdaRational13Delta.Added,BurdaAdjacentEvenDelta.Added,BurdaAdjacentDelta.Added,BurdaThreeDelta.Added,noR0,noR1,noR2,noR3,noR4,noF0,noF1,noF2,noF3,noF4,noF5,noF6,noF7,noF8,noF9,noF10,noF11,noF12,noF13,noF14,noAdj,noEven,noThree,noPoint,no471,noComplement,noDyadic,noOld471,noOld1037,or_false,false_and]
theorem noCompression (z : Point) : ¬CompressionDelta.Added (I z) := by
  rintro ⟨t,_,eq⟩
  exact CofLegacyJobs.noQ19 z _ eq
theorem noRepair (z : Point) : ¬RepairDelta.Added (I z) := by
  rintro (⟨t,_,eq⟩|⟨u,h,a,b,t,s,_,_,eq⟩)
  · exact CofLegacyJobs.noQ19 z _ eq
  · exact CofLegacyJobs.no167 z _ eq
theorem noR7 (z : Point) : ¬NexoR7Delta.Added (I z) := by
  rintro ⟨t,_,eq⟩
  exact CofLegacyJobs.noQ19 z _ eq
theorem noLastEven (z : Point) : ¬LastEvenDelta.Added (I z) := by
  rintro ⟨t,_,eq⟩
  exact CofLegacyJobs.noQ19 z _ eq
theorem screen2 (z : Point) : K2Live438.Updated (I z) ↔ K16Rest28Q19LastThreeOneUnion.Candidate (I z) ∨ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [screen]
  unfold CompressionDelta.Updated RepairDelta.Updated NexoR7Delta.Updated LastEvenDelta.Updated
  simp only [noCompression,noRepair,noR7,noLastEven,or_false]


end CofLegacyBase


namespace CofLegacyFinal
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock VecinosResiduals
open RebaseJointLast22GuardNo1873 (Delta)


set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem noNet15 (z : Point) : ¬Net15.Removed (I z) := by
  intro old
  obtain ⟨p,hp,u,eq⟩ := PortNightSeparation.old_in _ old
  have B : PortNightSeparation.oldRows.all (fun p => decide (8395318191768258157681 % Nat.gcd 18889465931478580854784 p.2 ≠ p.1 % Nat.gcd 18889465931478580854784 p.2))=true := by decide +kernel
  have D := of_decide_eq_true (List.all_eq_true.mp B p hp)
  have eqmod := congrArg (fun x : Nat => x % Nat.gcd 18889465931478580854784 p.2) eq
  have E := phase74 z
  have H := Nat.mod_mod_of_dvd (I z) (Nat.gcd_dvd_left 18889465931478580854784 p.2)
  rw [E] at H
  dsimp only at eqmod
  rw [←H] at eqmod
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right 18889465931478580854784 p.2),Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at eqmod
  exact D eqmod

theorem off (z : Point)(r : Nat) (ne : r≠1137) : I z%2048≠r := by rw [phase]; omega
theorem noJoint1001 (z : Point) : ¬Joint1001.Candidate (I z) := by
  have ho := noNet15 z
  have s1 := off z 1109 (by decide)
  have s2 := off z 1437 (by decide)
  have s3 := off z 1309 (by decide)
  have s4 := off z 413 (by decide)
  have s6 := off z 1465 (by decide)
  have s7 := off z 1785 (by decide)
  have s8 := off z 1019 (by decide)
  have s273 := off z 273 (by decide)
  have s105 := off z 105 (by decide)
  have s5 := off z 5 (by decide)
  have s17 := off z 17 (by decide)
  have s1873 := off z 1873 (by decide)
  have s1793 := off z 1793 (by decide)
  have s721 := off z 721 (by decide)
  have s1855 := off z 1855 (by decide)
  have s1001 := off z 1001 (by decide)
  have s149 := off z 149 (by decide)
  generalize he : I z=i at *
  rintro (prev|uv)
  · rcases prev with prev|⟨t,eq⟩
    · rcases prev with prev|⟨t,eq⟩
      · rcases prev with prev|⟨t,eq⟩
        · rcases prev with prev|⟨t,eq⟩
          · rcases prev with prev|⟨t,eq⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp prev with prev|⟨t,eq⟩
              · rcases prev with (((prev|net)|⟨t,eq⟩)|⟨t,eq⟩)|⟨t,eq⟩
                · exact ho prev
                · obtain ⟨⟨u,t⟩,eq⟩ := net
                  change i=Net11.target u t at eq
                  have e := congrArg (fun z : Nat => z%2048) eq
                  change i%2048=Net11.target u t%2048 at e
                  rw [Net11.target_phase] at e
                  cases u <;> simp only [Net11.phase] at e <;> first | exact s1 e | exact s2 e | exact s3 e | exact s4 e | exact s6 e | exact s7 e | exact s8 e
                · apply s273; rw [eq]; unfold Down273.J; omega
                · apply s105; rw [eq]; unfold Down273.A; omega
                · apply s5; rw [eq]; unfold Blind2.O; omega
              · apply s17; rw [eq]; omega
            · apply s17; rw [eq]; unfold Full2065.a; omega
          · apply s1873; rw [eq]; unfold Full2065.c; omega
        · apply s1793; rw [eq]; unfold No1873.k; omega
      · apply s721; rw [eq]; unfold No1793.p; omega
    · apply s1855; rw [eq]; unfold No1793.q; omega
  · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
    · apply s1001; rw [eq]; unfold No1855.u; omega
    · apply s149; rw [eq]; unfold No1855.v; omega

theorem noGate (z : Point) : ¬Delta (I z) := by
  rintro ((v7|six|nine)|recent)
  · exact off z 1021 (by decide) (PortV7TerminalWideUnion.candidatePhase _ v7)
  · obtain ⟨p,v,eq⟩ := six
    cases p
    · apply off z 41 (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off z 539 (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off z 379 (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off z 613 (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off z 545 (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off z 155 (by decide); rw [eq]; simp only [SixGate.origin]; omega
  · obtain ⟨p,v,eq⟩ := nine
    cases p
    · apply off z 203 (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off z 299 (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off z 319 (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off z 469 (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off z 473 (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off z 523 (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off z 347 (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off z 509 (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off z 385 (by decide); rw [eq]; simp only [RankGate.origin]; omega
  · rcases recent with ((⟨v,_,e⟩|⟨v,e⟩)|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩)|⟨v,_,e⟩
    all_goals apply off z 1021 (by decide)
    all_goals rw [e]
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22]
    all_goals omega
theorem noK17 (z : Point) : ¬K17FirstTwo.Candidate (I z) := by
  rintro (((((c|j)|j|j)|delta)|e)|extra)
  · rcases LTwoK17.splitAll c with x|x
    · exact noJoint1001 z x
    · exact off z 167 (by decide) (LTwoK17.phaseAll x)
  · exact off z 1021 (by decide) (LTwoK17.phaseJ j)
  · obtain ⟨v,e⟩ := j
    apply off z 1021 (by decide); rw [e]; unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad; omega
  · obtain ⟨v,_,e⟩ := j
    apply off z 1021 (by decide); rw [e]; unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad; omega
  · exact noGate z delta
  · exact off z 167 (by decide) (JointK17.phase e)
  · unfold K17FirstTwo.Extra K17FirstTwo.First at extra
    rcases extra with (v|x|p|f)|e
    · exact off z 167 (by decide) (V16K17.phase v)
    · exact off z 167 (by decide) (XHK17.phase x)
    · exact off z 167 (by decide) (PortXHK17.phase p)
    · exact off z 167 (by decide) (FiveXHK17.phase f)
    · obtain ⟨m,e⟩ := e
      apply off z 167 (by decide); rw [e]; unfold PartitionK17.org InputK17.org; omega

theorem screen (z : Point) : K2Live438.Updated (I z) ↔ R370ReserveShiftedSeedActive.Cut (I z) := by
  rw [CofLegacyBase.screen2]
  have no := K16Rest28Q19LastThreeOneUnion.retained (noK17 z) (off z 167 (by decide)) (off z 1021 (by decide))
  simp only [no,false_or]
end CofLegacyFinal

open NexoMersenneReserveComplete (seedMeet boundedBridge)
open NexoMersenneReserveClock (seed)
theorem noReserve (z : Point) : ¬R370ReserveShiftedSeedActive.Cut (I z) := by
  rintro ⟨p,g,v,E⟩
  obtain ⟨hu,hV,hd,htx,hsx,hty,hsy,hx,hy⟩ := g
  let u := p.u+p.V*v
  have K := NexoReserveSlope.seedForm p v
  change (NexoReserveShiftedSeedRouter.K p).eval v=seed u at K
  have Xmeet := Pruned370.meet_sound _ _ _ _ hx v
  have Ymeet := Pruned370.meet_sound _ _ _ _ hy v
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.x_eval,NexoReserveShiftedSeedRouter.x_eval,←E,K] at Xmeet
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.y_eval,NexoReserveShiftedSeedRouter.y_eval,←E,K] at Ymeet
  change orbit (X (I z)) p.tx=orbit (X (seed u)) p.sx at Xmeet
  change orbit (Y (seed u)) p.sy=orbit (Y (I z)) p.ty at Ymeet
  obtain ⟨k,l,kh,lh,J⟩ := boundedBridge _ _ _ _ _ _ _ _ 22 (seedMeet u) Xmeet Ymeet.symm (le_total _ _)
  have mh : max 22 (max p.sx p.sy)≤133 := max_le (by decide) (max_le hsx hsy)
  exact noMeet z k l (Nat.le_trans (by omega : k≤520) (mlarge z)) (Nat.le_trans (by omega : l≤520) (mlarge z)) J

theorem oldFresh (z : Point) : CentralBridge.LiveNow (I z) ∧ ¬K2Live438.Updated (I z) :=
  ⟨live z,fun h => noReserve z ((CofLegacyFinal.screen z).mp h)⟩


theorem dyadic (i v : Nat) (D : 9*i+7=2^520*v) :
    i%18889465931478580854784=8395318191768258157681 := by
  have E : Nat.ModEq 18889465931478580854784 (9*i+7) (9*8395318191768258157681+7) := by
    change (9*i+7)%18889465931478580854784=(9*8395318191768258157681+7)%18889465931478580854784
    rw [D,Nat.mul_mod,show (2:Nat)^520%18889465931478580854784=0 by decide +kernel,Nat.zero_mul,Nat.zero_mod]
  have H := Nat.ModEq.add_right_cancel' 7 E
  have G := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 18889465931478580854784 9=1) H
  exact G

theorem notGolden (i : Nat) (ph : i%2048=1137) : ¬K2Golden149.Added i := by
  rintro ⟨r,_,n,eq⟩
  rw [eq] at ph
  have g : GG149.I (r+27*n)%2048=149 := by
    unfold GG149.I GG149.family Prog.at
    rw [Nat.add_mod,Nat.mul_mod]
    simp only [Nat.reducePow,Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.add_zero]
  exact absurd (ph.symm.trans g) (by decide)

theorem fresh (i t : Nat) (E : 9*i+7=2^5336*u t) :
    LiveNow i ∧ ¬K2Reserve92.Updated i := by
  let v := 2^4816*u t
  have D : 9*i+7=2^520*v := by
    unfold v
    rw [←Nat.mul_assoc,←Nat.pow_add]
    exact E
  have dy := dyadic i v D
  let z : Point := ⟨i,dy,ternary i t E,fun l k => separate i v l k D⟩
  have old : LiveNow i ∧ ¬K2Live438.Updated i := oldFresh z
  have ph : i%2048=1137 := phase z
  have gold := notGolden i ph
  exact ⟨old.1,fun h => h.elim (fun p => p.elim old.2 gold) (outside92 i t E)⟩
end K2Fresh108
