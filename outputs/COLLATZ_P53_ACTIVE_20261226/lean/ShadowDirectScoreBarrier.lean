import ShadowFinalArmClockBound
namespace ShadowDirectScoreBarrier
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

theorem slopeExact (n a d b e : Nat) (h : AffineTrace.go n a d=some (b,e)) (t : Nat) :
    2^n*e=3^(oddCount (a+d*t) n)*d := by
  induction n generalizing a d with
  | zero =>
    simp [AffineTrace.go] at h
    obtain ⟨_,rfl⟩ := h
    simp [oddCount]
  | succ n ih =>
    simp only [AffineTrace.go] at h
    split at h
    next hd =>
      split at h
      next ha =>
        have parity : (a+d*t)%2=0 := by rw [Nat.add_mod,Nat.mul_mod,ha,hd]; simp
        have first : oddCount (a+d*t) 1=0 := by simp [oddCount,orbit,parity]
        have step := AffineTrace.sound 1 a d (a/2) (d/2) (by simp [AffineTrace.go,hd,ha]) t
        have eq := ih _ _ h
        have oc : oddCount (a+d*t) (n+1)=oddCount (a/2+d/2*t) n := by
          rw [show n+1=1+n by omega,oddCount_add,first,step,Nat.zero_add]
        rw [oc]
        calc
          2^(n+1)*e = 2*(2^n*e) := by rw [Nat.pow_succ]; ac_rfl
          _ = 2*(3^(oddCount (a/2+d/2*t) n)*(d/2)) := by rw [eq]
          _ = 3^(oddCount (a/2+d/2*t) n)*(2*(d/2)) := by ac_rfl
          _ = _ := by rw [show 2*(d/2)=d by omega]
      next ha =>
        have ha1 : a%2=1 := by omega
        have parity : (a+d*t)%2=1 := by rw [Nat.add_mod,Nat.mul_mod,ha1,hd]; simp
        have first : oddCount (a+d*t) 1=1 := by simp [oddCount,orbit,parity]
        have step := AffineTrace.sound 1 a d ((3*a+1)/2) (3*(d/2)) (by simp [AffineTrace.go,hd,ha]) t
        have eq := ih _ _ h
        let z := oddCount ((3*a+1)/2+3*(d/2)*t) n
        have oc : oddCount (a+d*t) (n+1)=z+1 := by
          rw [show n+1=1+n by omega,oddCount_add,first,step]
          dsimp [z]
          omega
        have eq' : 2^n*e=3^z*(3*(d/2)) := eq
        rw [oc]
        calc
          2^(n+1)*e = 2*(2^n*e) := by rw [Nat.pow_succ]; ac_rfl
          _ = 2*(3^z*(3*(d/2))) := by rw [eq']
          _ = 3^(z+1)*(2*(d/2)) := by rw [Nat.pow_succ]; ac_rfl
          _ = _ := by rw [show 2*(d/2)=d by omega]
    next => contradiction

theorem clockUniqueOne (k l o u : Nat) (eq : 2^k*3^o=2^l*3^u) : k≤l := by
  apply Classical.byContradiction
  intro no
  let t := k-(l+1)
  have he : k=l+1+t := by dsimp [t]; omega
  have E : 2^l*(2*(2^t*3^o))=2^l*3^u := by
    calc
      _ = 2^k*3^o := by rw [he,Nat.pow_add,Nat.pow_succ]; ac_rfl
      _ = _ := eq
  have F := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) : 0<2^l) E
  have odd : 3^u%2=1 := by rw [Nat.pow_mod]; simp
  omega

theorem powUnique (k l o u : Nat) (eq : 2^k*3^o=2^l*3^u) : k=l ∧ o=u := by
  have kl := Nat.le_antisymm (clockUniqueOne k l o u eq) (clockUniqueOne l k u o eq.symm)
  subst l
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) : 0<2^k) eq
  have lo : o≤u := (Nat.pow_le_pow_iff_right (by decide : 1<(3:Nat))).mp (Nat.le_of_eq e)
  have lu : u≤o := (Nat.pow_le_pow_iff_right (by decide : 1<(3:Nat))).mp (Nat.le_of_eq e.symm)
  exact ⟨rfl,Nat.le_antisymm lo lu⟩

theorem directClocks (a d k l x e t : Nat) (hd : 0<d)
    (hx : AffineTrace.go k (3*a+2) (3*d)=some (x,e))
    (hy : AffineTrace.go l (27*a+20) (27*d)=some (x,e)) :
    k=l ∧ oddCount (X (a+d*t)) k=oddCount (Y (a+d*t)) l+2 := by
  have px := (xp_at ⟨a,d⟩ t)
  have py := (yp_at ⟨a,d⟩ t)
  dsimp only [xp,Prog.at] at px
  dsimp only [yp,Prog.at] at py
  have xeq := slopeExact _ _ _ _ _ hx t
  have yeq := slopeExact _ _ _ _ _ hy t
  rw [px] at xeq
  rw [py] at yeq
  let ox := oddCount (X (a+d*t)) k
  let oy := oddCount (Y (a+d*t)) l
  have hs : 2^l*3^ox*(3*d)=2^k*3^(oy+2)*(3*d) := by
    calc
      _ = 2^l*(3^ox*(3*d)) := by ac_rfl
      _ = 2^l*(2^k*e) := by rw [←xeq]
      _ = 2^k*(2^l*e) := by ac_rfl
      _ = 2^k*(3^oy*(27*d)) := by rw [yeq]
      _ = _ := by rw [Nat.pow_add]; simp only [Nat.reducePow]; rw [show (27:Nat)=3*9 by decide]; ac_rfl
  have H := Nat.eq_of_mul_eq_mul_right (by omega : 0<3*d) hs
  obtain ⟨kl,ou⟩ := powUnique _ _ _ _ H
  exact ⟨kl.symm,ou⟩

theorem scoreNecessary (a d k l x e t : Nat) (hd : 0<d)
    (hx : AffineTrace.go k (3*a+2) (3*d)=some (x,e))
    (hy : AffineTrace.go l (27*a+20) (27*d)=some (x,e))
    {sx sy : Int} (px : Has (X (a+d*t)) sx) (py : Has (Y (a+d*t)) sy) :
    sx-sy= -4 := by
  have clk := directClocks a d k l x e t hd hx hy
  have ex := AffineTrace.sound _ _ _ _ _ hx t
  have ey := AffineTrace.sound _ _ _ _ _ hy t
  have pa := xp_at ⟨a,d⟩ t
  have pb := yp_at ⟨a,d⟩ t
  dsimp only [xp,Prog.at] at pa
  dsimp only [yp,Prog.at] at pb
  rw [pa] at ex
  rw [pb] at ey
  have fx := P53Balance.forward k px
  have fy := P53Balance.forward l py
  rw [ex] at fx
  rw [ey] at fy
  have u := P53Balance.unique fx fy
  unfold score at u
  obtain ⟨kl,oc⟩ := clk
  omega

theorem noRefinement (a d k l t : Nat) (hd : 0<d)
    {sx sy : Int} (px : Has (X (a+d*t)) sx) (py : Has (Y (a+d*t)) sy)
    (diff : sx-sy≠ -4) :
    Phase85Unweighted.meet (xp ⟨a,d⟩) k (yp ⟨a,d⟩) l≠true := by
  intro h
  unfold Phase85Unweighted.meet xp yp at h
  split at h
  next A B hx hy =>
    have eq : A=B := of_decide_eq_true h
    rcases A with ⟨x,e⟩
    subst B
    exact diff (scoreNecessary _ _ _ _ _ _ _ hd hx hy px py)
  next => contradiction
end ShadowDirectScoreBarrier
