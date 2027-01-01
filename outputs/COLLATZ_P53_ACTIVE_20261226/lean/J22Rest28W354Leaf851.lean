import J22Rest28W354Union229
import J22Rest28W66Retained
namespace J22Rest28W354Leaf851
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 15000000

theorem payGuarded (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (498295668872389472018481918864381+1642875177895785304339727354167296*t)) :
    Transfer (5131420497602870728596935689299+16918235275724100929608539439104*t) := by
  have T1 := J22Rest28RankedCore.pay 498295668872389472018481918864381 1642875177895785304339727354167296 811806758409829158235062091465 2676517690104789404879475965952 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 498295668872389472018481918864381 1642875177895785304339727354167296 256860732153110007097812614875 846866925384718522637646692352 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 498295668872389472018481918864381 1642875177895785304339727354167296 1409386733350397844158093907 4646732100876370494582423552 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 498295668872389472018481918864381 1642875177895785304339727354167296 38053441800460741792268535537 125461766723662003353725435904 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨5131420497602870728596935689299,16918235275724100929608539439104⟩) 22 (xp ⟨811806758409829158235062091465,2676517690104789404879475965952⟩) 13 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨811806758409829158235062091465,2676517690104789404879475965952⟩) 25 (xp ⟨256860732153110007097812614875,846866925384718522637646692352⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨256860732153110007097812614875,846866925384718522637646692352⟩) 17 (xp ⟨1409386733350397844158093907,4646732100876370494582423552⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨1409386733350397844158093907,4646732100876370494582423552⟩) 10 (xp ⟨38053441800460741792268535537,125461766723662003353725435904⟩) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨38053441800460741792268535537,125461766723662003353725435904⟩) 0 (yp ⟨5131420497602870728596935689299,16918235275724100929608539439104⟩) 15 (by decide +kernel) t
  rw [yp_at,yp_at] at H4

  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))



def c0 : Nat := 104082174942223566746451
def cd : Nat := 126050675479502237808768
def C (z : Nat) := c0+cd*z
private theorem residue (a m r p v0 g sd inv k z v : Nat)
    (hg : 0<g) (hd : cd=g*sd) (hm : m=g*p)
    (hinv : inv*sd=1+p*k) (hr : r<p)
    (h0 : C r=a+m*v0) (h : C z=a+m*v) : z%p=r := by
  change c0+cd*r=a+m*v0 at h0
  change c0+cd*z=a+m*v at h
  have e : cd*z+m*v0=cd*r+m*v := by
    apply Nat.add_left_cancel (n:=c0)
    calc
      c0+(cd*z+m*v0) = (c0+cd*z)+m*v0 := by ac_rfl
      _ = (a+m*v)+m*v0 := by rw [h]
      _ = (a+m*v0)+m*v := by ac_rfl
      _ = (c0+cd*r)+m*v := by rw [h0]
      _ = c0+(cd*r+m*v) := by ac_rfl
  have eq : sd*z+p*v0=sd*r+p*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    simp only [Nat.mul_add, ←Nat.mul_assoc]
    rw [hd,hm] at e
    exact e
  have red (x y : Nat) : (inv*(sd*x+p*y))%p=x%p := by
    have mulEq : inv*(sd*x+p*y)=x+p*(k*x+inv*y) := by
      rw [Nat.mul_add,←Nat.mul_assoc,hinv,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      ac_rfl
    rw [mulEq]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [←red z v0,eq,red r v,Nat.mod_eq_of_lt hr]


def DirectHit (z : Nat) : Prop := z%1048576=970050 ∨ z%268435456=50380098 ∨ z%8589934592=2885442882 ∨ z%549755813888=10121518402 ∨ z%1099511627776=685596450114 ∨ z%4398046511104=200898420034 ∨ z%590295810358705651712=23448080061313621314
theorem directPay (z : Nat) (h : DirectHit z) : Transfer (C z) := by
  rcases h with h|h|h|h|h|h|h
  · have eq : z=970050+1048576*(z/1048576) := by omega
    have hC : C z=317768787+402653184*(303674642818833609446+328256967394537077627*(z/1048576)) := by
      calc
        C z = C (970050+1048576*(z/1048576)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[0]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=50380098+268435456*(z/268435456) := by omega
    have hC : C z=44969804883+103079215104*(61607429599638705008+328256967394537077627*(z/268435456)) := by
      calc
        C z = C (50380098+268435456*(z/268435456)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[1]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=2885442882+8589934592*(z/8589934592) := by omega
    have hC : C z=397841843283+3298534883328*(110264719732399148273+328256967394537077627*(z/8589934592)) := by
      calc
        C z = C (2885442882+8589934592*(z/8589934592)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[2]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=10121518402+549755813888*(z/549755813888) := by omega
    have hC : C z=70218589717587+211106232532992*(6043517598917912175+328256967394537077627*(z/549755813888)) := by
      calc
        C z = C (10121518402+549755813888*(z/549755813888)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[3]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=685596450114+1099511627776*(z/1099511627776) := by omega
    have hC : C z=349602131264595+422212465065984*(204683430248362775662+328256967394537077627*(z/1099511627776)) := by
      calc
        C z = C (685596450114+1099511627776*(z/1099511627776)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[4]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=200898420034+4398046511104*(z/4398046511104) := by omega
    have hC : C z=54227155600467+1688849860263936*(14994454003268810936+328256967394537077627*(z/4398046511104)) := by
      calc
        C z = C (200898420034+4398046511104*(z/4398046511104)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[5]) _ (by simp [Phase1107AdaptiveDirect.rows])
  · have eq : z=23448080061313621314+590295810358705651712*(z/590295810358705651712) := by omega
    have hC : C z=95112390872172898862163+226673591177742970257408*(13039217824490197930+328256967394537077627*(z/590295810358705651712)) := by
      calc
        C z = C (23448080061313621314+590295810358705651712*(z/590295810358705651712)) := congrArg C eq
        _ = _ := by unfold C c0 cd; omega
    rw [hC]
    exact Phase1107AdaptiveDirect.direct (Phase1107AdaptiveDirect.rows[6]) _ (by simp [Phase1107AdaptiveDirect.rows])
theorem notGuard (z : Nat) (hz : z%134217728≠40709186) : ¬ Phase1107GuardedCandidate.Cut (C z) := by
  rintro ⟨v,h,_⟩
  apply hz
  have eq : C z=11239179347+17179869184*v := by rw [h]; rfl
  exact residue 11239179347 17179869184 40709186 134217728 298687984328884091728 128 984770902183611232881 129306257 948734874754219466947 z v
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
theorem notNet (z : Nat) (hz : ¬DirectHit z) : ¬Phase1107AdaptiveNet.Cut (C z) := by
  rintro ⟨rr, hr, v, eq, _⟩
  have hc : rr=Phase1107AdaptiveDirect.rows[0] ∨ rr=Phase1107AdaptiveDirect.rows[1] ∨ rr=Phase1107AdaptiveDirect.rows[2] ∨ rr=Phase1107AdaptiveDirect.rows[3] ∨ rr=Phase1107AdaptiveDirect.rows[4] ∨ rr=Phase1107AdaptiveDirect.rows[5] ∨ rr=Phase1107AdaptiveDirect.rows[6] := by
    simpa [Phase1107AdaptiveDirect.rows] using hr
  rcases hc with h|h|h|h|h|h|h
  · rw [h] at eq
    change C z=317768787+402653184*v at eq
    have hmod := residue 317768787 402653184 970050 1048576 303674642818833609446 384 328256967394537077627 994227 311242999955910124853 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inl hmod)
  · rw [h] at eq
    change C z=44969804883+103079215104*v at eq
    have hmod := residue 44969804883 103079215104 50380098 268435456 61607429599638705008 384 328256967394537077627 253701043 310238953679841194660 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inl hmod))
  · rw [h] at eq
    change C z=397841843283+3298534883328*v at eq
    have hmod := residue 397841843283 3298534883328 2885442882 8589934592 110264719732399148273 384 328256967394537077627 5622410163 214855571924080710850 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inl hmod)))
  · rw [h] at eq
    change C z=70218589717587+211106232532992*v at eq
    have hmod := residue 70218589717587 211106232532992 10121518402 549755813888 6043517598917912175 384 328256967394537077627 228960709555 136711511315344448893 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inr (Or.inl hmod))))
  · rw [h] at eq
    change C z=349602131264595+422212465065984*v at eq
    have hmod := residue 349602131264595 422212465065984 685596450114 1099511627776 204683430248362775662 384 328256967394537077627 778716523443 232484239354940763260 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmod)))))
  · rw [h] at eq
    change C z=54227155600467+1688849860263936*v at eq
    have hmod := residue 54227155600467 1688849860263936 200898420034 4398046511104 14994454003268810936 384 328256967394537077627 778716523443 58121059838735190815 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hmod))))))
  · rw [h] at eq
    change C z=95112390872172898862163+226673591177742970257408*v at eq
    have hmod := residue 95112390872172898862163 226673591177742970257408 23448080061313621314 590295810358705651712 13039217824490197930 384 328256967394537077627 435665082969516616627 242268531176529637444 z v
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq
    exact hz (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmod))))))
theorem pay (z : Nat) (ih : RankedUnion.Lower Joint1001.Candidate (10107083799652812250770429+12240373923598120393900032*z)) : Transfer (104082174942223566746451+126050675479502237808768*z) := by
  by_cases hd : DirectHit z
  · exact directPay z hd
  by_cases hg : z%134217728=40709186
  · have eq : z=40709186+134217728*(z/134217728) := by omega
    rw [show 10107083799652812250770429+12240373923598120393900032*z=498295668872389472018481918864381+1642875177895785304339727354167296*(z/134217728) by omega] at ih
    rw [show 104082174942223566746451+126050675479502237808768*z=5131420497602870728596935689299+16918235275724100929608539439104*(z/134217728) by omega]
    exact payGuarded _ ih
  exact J22Rest28W66Retained.pay 10107083799652812250770429 12240373923598120393900032 104082174942223566746451 126050675479502237808768 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (notNet z hd) (notGuard z hg) (by decide +kernel) (by decide +kernel)
end J22Rest28W354Leaf851
