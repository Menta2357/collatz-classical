import C3EvenPoint
namespace C3EvenTotal
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org)
open Q19All (low)
open C3EvenCRT (lowPlus)
set_option maxHeartbeats 1000000

theorem phase79 {c : Nat} (h : c%512=79) : c%4=3 ∧ c%16≠3 := by omega
theorem phase13451 {c : Nat} (h : c%16384=13451) : c%4=3 ∧ c%16≠3 := by omega

theorem family79 (n : Nat) :
    ∃ w, ∀ v, Get (org (2*(w+2^(n+9)*v))) →
      Transfer (org (2*(w+2^(n+9)*v))) := by
  obtain ⟨w,hw⟩ := C3EvenCRT.all79Terminal n
  refine ⟨w,fun v get => ?_⟩
  obtain ⟨d,eq,en,mod⟩ := hw v
  have eql : low.at (w+2^(n+9)*v)+1=2^n*d := by
    rw [←eq]
    dsimp [lowPlus,Prog.at]
    omega
  have ok := C3EvenPoint.seedPoint eq (Or.inl mod)
  exact C3EvenBridge.transferEven _ n d eql en ok get

theorem family13451 (n : Nat) :
    ∃ w, ∀ v, Get (org (2*(w+2^(n+14)*v))) →
      Transfer (org (2*(w+2^(n+14)*v))) := by
  obtain ⟨w,hw⟩ := C3EvenCRT.all13451Terminal n
  refine ⟨w,fun v get => ?_⟩
  obtain ⟨d,eq,en,mod⟩ := hw v
  have eql : low.at (w+2^(n+14)*v)+1=2^n*d := by
    rw [←eq]
    dsimp [lowPlus,Prog.at]
    omega
  have ok := C3EvenPoint.seedPoint eq (Or.inr mod)
  exact C3EvenBridge.transferEven _ n d eql en ok get
end C3EvenTotal
