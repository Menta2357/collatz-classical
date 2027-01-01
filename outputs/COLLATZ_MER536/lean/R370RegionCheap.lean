import R370GlobalRegion
namespace R370RegionCheap
open CollatzCharacterBridge.CoberturaV4Kernel
open CollatzCharacterBridge.CoberturaInverted (cylinder converges_shift)
open TerrasClock (orbit shortcut shortcut_odd)
set_option maxHeartbeats 1500000

theorem cheap3 (k v : Nat) (ih : IH v) (price : 4*k<v)
    (small : ∀ m<3+18*k,0<m→C m) : C (3+18*k) := by
  have hx : X (4*k)=2+12*k := by unfold X CollatzCharacterBridge.CoberturaInverted.X; omega
  have hy : Y (4*k)=2^2*shortcut (3+18*k) := by
    have h := shortcut_odd (x:=3+18*k) (by omega)
    unfold Y CollatzCharacterBridge.CoberturaInverted.Y
    norm_num
    omega
  have ha : C (X (4*k)) := by
    rw [hx]
    exact small _ (by omega) (by omega)
  have h : C (Y (4*k)) := ih _ price ha
  rw [hy,two_pow_converges] at h
  exact (C_step _).mp h

theorem cheap4 (k v : Nat) (ih : IH v) (price : k<v)
    (small : ∀ m<13+18*k,0<m→C m) : C (13+18*k) := by
  have hx : X k=2+3*k := by unfold X CollatzCharacterBridge.CoberturaInverted.X; omega
  have hy : Y k=shortcut (13+18*k) := by
    have h := shortcut_odd (x:=13+18*k) (by omega)
    unfold Y CollatzCharacterBridge.CoberturaInverted.Y
    omega
  have ha : C (X (k)) := by
    rw [hx]
    exact small _ (by omega) (by omega)
  have h : C (Y (k)) := ih _ price ha
  rw [hy] at h
  exact (C_step _).mp h

theorem cheap10 (k v : Nat) (ih : IH v) (price : 2+4*k<v)
    (small : ∀ m<37+54*k,0<m→C m) : C (37+54*k) := by
  have hx : X (2+4*k)=8+12*k := by unfold X CollatzCharacterBridge.CoberturaInverted.X; omega
  have hy : Y (2+4*k)=2^1*(37+54*k) := by unfold Y CollatzCharacterBridge.CoberturaInverted.Y; norm_num; omega
  have ha : C (X (2+4*k)) := by
    rw [hx]
    exact small _ (by omega) (by omega)
  have h : C (Y (2+4*k)) := ih _ price ha
  rw [hy,two_pow_converges] at h
  exact h

theorem cheap16 (k v : Nat) (ih : IH v) (price : 12+16*k<v)
    (small : ∀ m<43+54*k,0<m→C m) : C (43+54*k) := by
  have hx : X (12+16*k)=38+48*k := by unfold X CollatzCharacterBridge.CoberturaInverted.X; omega
  have hy : Y (12+16*k)=2^3*(43+54*k) := by unfold Y CollatzCharacterBridge.CoberturaInverted.Y; norm_num; omega
  have ha : C (X (12+16*k)) := by
    rw [hx]
    exact small _ (by omega) (by omega)
  have h : C (Y (12+16*k)) := ih _ price ha
  rw [hy,two_pow_converges] at h
  exact h

theorem cheap7_books (k : Nat) :
    orbit (X (260+1024*k)) 10=orbit (27+108*k) 2 := by
  have hx : X (260+1024*k)=782+2^10*(3*k) := by unfold X CollatzCharacterBridge.CoberturaInverted.X; norm_num; omega
  have hw : 27+108*k=27+2^2*(27*k) := by norm_num; omega
  have a := (cylinder 782 10 (3*k)).1
  have b := (cylinder 27 2 (27*k)).1
  rw [hx,hw,a,b]
  norm_num [show orbit 782 10=62 by decide,show TerrasClock.oddCount 782 10=4 by decide,
    show orbit 27 2=62 by decide,show TerrasClock.oddCount 27 2=2 by decide]
  omega

theorem cheap7 (k v : Nat) (ih : IH v) (price : 260+1024*k<v)
    (small : ∀ m<55+216*k,0<m→C m) : C (55+216*k) := by
  have hw : C (27+108*k) := small _ (by omega) (by omega)
  have he := (converges_shift (27+108*k) 2).mpr hw
  rw [←cheap7_books] at he
  have hx := (converges_shift (X (260+1024*k)) 10).mp he
  have hy : Y (260+1024*k)=2^7*(55+216*k) := by unfold Y CollatzCharacterBridge.CoberturaInverted.Y; norm_num; omega
  have h : C (Y (260+1024*k)) := ih _ price hx
  rw [hy,two_pow_converges] at h
  exact h

end R370RegionCheap
