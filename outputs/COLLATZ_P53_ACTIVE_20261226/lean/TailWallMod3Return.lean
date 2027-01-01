import TailSmallOrbitFrontier
namespace TailWallMod3Return
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522 NewDown)
set_option maxHeartbeats 1500000
private theorem cheap (a d b s t : Nat) (w : AutoRank.high weights522 b s=1)
    (h : b+s*t<a+d*t) :
    newRank (b+s*t)<newRank (a+d*t) := by
  have wu := AutoRank.upper weights522 b s t
  rw [w] at wu
  have wl := AutoRank.baseBound (fun g => decide ((a+d*t)%g.m=g.r)) weights522
  unfold newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ wu) ?_
  rw [Nat.one_mul]
  have L := Nat.mul_le_mul_right (2*(a+d*t)+1) wl
  rw [Nat.one_mul] at L
  exact Nat.lt_of_lt_of_le (by omega) L
theorem thirdRank (t : Nat) : newRank (32+64*t)<newRank (98+192*t) :=
  cheap 98 192 32 64 t (by decide +kernel) (by omega)
theorem thirdIff (t : Nat) : Transfer (98+192*t) ↔ Transfer (32+64*t) := by
  have A := shift_meet ⟨296,576⟩ 6 ⟨98,192⟩ 6 (by decide +kernel) t
  have B := shift_meet ⟨884,1728⟩ 6 ⟨2666,5184⟩ 6 (by decide +kernel) t
  have C := shift_meet ⟨98,192⟩ 6 ⟨296,576⟩ 6 (by decide +kernel) t
  have D := shift_meet ⟨2666,5184⟩ 6 ⟨884,1728⟩ 6 (by decide +kernel) t
  dsimp only [Prog.at] at A B C D
  change (Converges (3*(98+192*t)+2)→Converges (27*(98+192*t)+20)) ↔
    (Converges (3*(32+64*t)+2)→Converges (27*(32+64*t)+20))
  rw [show 3*(98+192*t)+2=296+576*t by omega,show 27*(98+192*t)+20=2666+5184*t by omega,
      show 3*(32+64*t)+2=98+192*t by omega,show 27*(32+64*t)+20=884+1728*t by omega]
  exact ⟨fun h x => D (h (C x)),fun h x => B (h (A x))⟩
theorem third (t : Nat) (all : ∀ i, newRank i<newRank (98+192*t)→Transfer i) : Transfer (98+192*t) :=
  (thirdIff t).mpr (all _ (thirdRank t))

theorem smallDown (t : Nat) : NewDown (488+768*t) (68+108*t) :=
  AutoRank.sound weights522 ⟨488,768,68,108⟩ (by decide +kernel) t
theorem smallIff (t : Nat) : Transfer (488+768*t) ↔ Transfer (68+108*t) := by
  have A := shift_meet ⟨1466,2304⟩ 8 ⟨206,324⟩ 2 (by decide +kernel) t
  have B := shift_meet ⟨1856,2916⟩ 2 ⟨13196,20736⟩ 8 (by decide +kernel) t
  have C := shift_meet ⟨206,324⟩ 2 ⟨1466,2304⟩ 8 (by decide +kernel) t
  have D := shift_meet ⟨13196,20736⟩ 8 ⟨1856,2916⟩ 2 (by decide +kernel) t
  dsimp only [Prog.at] at A B C D
  change (Converges (3*(488+768*t)+2)→Converges (27*(488+768*t)+20)) ↔
    (Converges (3*(68+108*t)+2)→Converges (27*(68+108*t)+20))
  rw [show 3*(488+768*t)+2=1466+2304*t by omega,show 27*(488+768*t)+20=13196+20736*t by omega,
      show 3*(68+108*t)+2=206+324*t by omega,show 27*(68+108*t)+20=1856+2916*t by omega]
  exact ⟨fun h x => D (h (C x)),fun h x => B (h (A x))⟩
theorem small (t : Nat) (all : ∀ i, NewDown (488+768*t) i→Transfer i) : Transfer (488+768*t) :=
  (smallIff t).mpr (all _ (smallDown t))

theorem heavyDown (t : Nat) : NewDown (323+384*t) (2914+3456*t) :=
  AutoRank.sound weights522 ⟨323,384,2914,3456⟩ (by decide +kernel) t
theorem heavyIff (t : Nat) : Transfer (323+384*t) ↔ Transfer (2914+3456*t) := by
  have A := shift_meet ⟨971,1152⟩ 6 ⟨8744,10368⟩ 6 (by decide +kernel) t
  have B := shift_meet ⟨78698,93312⟩ 6 ⟨8741,10368⟩ 6 (by decide +kernel) t
  have C := shift_meet ⟨8744,10368⟩ 6 ⟨971,1152⟩ 6 (by decide +kernel) t
  have D := shift_meet ⟨8741,10368⟩ 6 ⟨78698,93312⟩ 6 (by decide +kernel) t
  dsimp only [Prog.at] at A B C D
  change (Converges (3*(323+384*t)+2)→Converges (27*(323+384*t)+20)) ↔
    (Converges (3*(2914+3456*t)+2)→Converges (27*(2914+3456*t)+20))
  rw [show 3*(323+384*t)+2=971+1152*t by omega,show 27*(323+384*t)+20=8741+10368*t by omega,
      show 3*(2914+3456*t)+2=8744+10368*t by omega,show 27*(2914+3456*t)+20=78698+93312*t by omega]
  exact ⟨fun h x => D (h (C x)),fun h x => B (h (A x))⟩
theorem heavy (t : Nat) (all : ∀ i, NewDown (323+384*t) i→Transfer i) : Transfer (323+384*t) :=
  (heavyIff t).mpr (all _ (heavyDown t))
end TailWallMod3Return
