import ShadowChargePrice

namespace ShadowChargeUniformLink
open TerrasClock P53Balance CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

/-- All parameters have the same two books after a finite common dyadic lift. -/
theorem liftLink {x dx y dy : Nat} (h : Link x dx y dy) :
    ∃ S : Nat, 0<S ∧ ∀ q t : Nat,
      Converges (x+dx*(S*q)*t) ↔ Converges (y+dy*(S*q)*t) := by
  obtain ⟨k,l,meet,coef⟩ := h
  refine ⟨2^(k+l),Nat.pow_pos (by decide),?_⟩
  intro q t
  have E1 : x+dx*(2^(k+l)*q)*t=x+2^k*(dx*2^l*q*t) := by rw [Nat.pow_add]; ac_rfl
  have E2 : y+dy*(2^(k+l)*q)*t=y+2^l*(dy*2^k*q*t) := by rw [Nat.pow_add]; ac_rfl
  have A := (CollatzCharacterBridge.CoberturaInverted.cylinder x k (dx*2^l*q*t)).1
  have B := (CollatzCharacterBridge.CoberturaInverted.cylinder y l (dy*2^k*q*t)).1
  rw [← E1] at A
  rw [← E2] at B
  have eq : orbit (x+dx*(2^(k+l)*q)*t) k=orbit (y+dy*(2^(k+l)*q)*t) l := by
    rw [A,B,meet]
    calc
      _ = orbit y l+(2^l*(3^(oddCount x k)*dx))*q*t := by ac_rfl
      _ = orbit y l+(2^k*(3^(oddCount y l)*dy))*q*t := by rw [coef]
      _ = _ := by ac_rfl
  have H := converges_shift (x+dx*(2^(k+l)*q)*t) k
  rw [eq] at H
  exact H.symm.trans (converges_shift (y+dy*(2^(k+l)*q)*t) l)

def period : List AutoRank.Sector → Nat
  | [] => 1
  | s::ss => s.m*period ss

theorem periodDvd (ss : List AutoRank.Sector) (s : AutoRank.Sector) (h : s ∈ ss) :
    s.m ∣ period ss := by
  induction ss with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with e|e
    · subst a
      exact ⟨period as,rfl⟩
    · obtain ⟨q,hq⟩ := ih e
      exact ⟨a.m*q,by simp only [period,hq]; ac_rfl⟩

theorem periodPos (ss : List AutoRank.Sector) (h : ∀ s ∈ ss, 0<s.m) :
    0<period ss := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (h s (by simp)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem allPos : weights522.all (fun s => decide (0<s.m))=true := by decide +kernel

theorem fixedPeriodPos : 0<period weights522 := by
  apply periodPos
  intro s hs
  have H := List.all_eq_true.mp allPos s hs
  exact of_decide_eq_true H

theorem weightStable (ss : List AutoRank.Sector) (a d t : Nat)
    (div : ∀ s ∈ ss, s.m ∣ d) :
    AutoRank.wt ss (a+d*t)=AutoRank.wt ss a := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have H := div s (by simp)
    obtain ⟨u,hu⟩ := H
    have mod : (a+d*t)%s.m=a%s.m := by
      rw [hu,Nat.mul_assoc,Nat.add_mod,Nat.mul_mod]
      simp
    unfold AutoRank.wt AutoRank.bound
    rw [mod]
    have tail := ih (fun z hz => div z (List.mem_cons_of_mem _ hz))
    exact congrArg (fun z => max (if decide (a%s.m=s.r) then s.w else 1) z) tail

theorem stable (a d t : Nat) (h : period weights522 ∣ d) :
    AutoRank.wt weights522 (a+d*t)=AutoRank.wt weights522 a :=
  weightStable weights522 a d t (fun s hs => Nat.dvd_trans (periodDvd weights522 s hs) h)

end ShadowChargeUniformLink
