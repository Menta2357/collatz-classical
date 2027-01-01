import CollatzResidualBase0W768Complete

/-! The twenty r ≡ 2 (mod 4) rows of the frozen Base65 selector. -/
namespace Base65SelectorTwo
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine outside)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-! Residue 2 modulo 64; original a ≡ 65 (mod 81). -/
def r002_a (j : Nat) := 4034+5184*j
def r002_u (j : Nat) := 1008+1296*j
def r002_v (j : Nat) := 48418+62208*j
def r002_M1 (j : Nat) := 3026+3888*j
def r002_M2 (j : Nat) := 27236+34992*j
def r002_M3 (j : Nat) := 15320+19683*j

theorem r002_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r002_u j) := by
  apply outside rem
  · exact ⟨1,505+648*j,by decide,by omega,by unfold r002_u; omega⟩
  · refine ⟨by unfold r002_u; omega,by unfold r002_u; omega,?_⟩
    unfold r002_u
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r002_u; omega

theorem r002_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r002_v j) := by
  apply outside rem
  · exact ⟨2,12105+15552*j,by decide,by omega,by unfold r002_v; omega⟩
  · refine ⟨by unfold r002_v; omega,by unfold r002_v; omega,?_⟩
    unfold r002_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r002_v; omega

theorem r002_xa (j : Nat) : Path (X (r002_a j)) 2 (r002_M1 j) 0 0 "EE" := by
  have base : Path 12104 2 3026 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r002_a j) = 12104+15552*j by unfold X r002_a; omega,
      show r002_M1 j = 3026+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r002_xu (j : Nat) : Path (X (r002_u j)) 0 (r002_M1 j) 0 0 "" := by
  have base : Path 3026 0 3026 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r002_u j) = 3026+3888*j by unfold X r002_u; omega,
      show r002_M1 j = 3026+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r002_yu (j : Nat) : Path (Y (r002_u j)) 0 (r002_M2 j) 0 0 "" := by
  have base : Path 27236 0 27236 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r002_u j) = 27236+34992*j by unfold Y r002_u; omega,
      show r002_M2 j = 27236+34992*j by rfl]
  exact liftAffine (z:=34992) base (by decide) (by decide) j

theorem r002_xv (j : Nat) : Path (X (r002_v j)) 4 (r002_M2 j) 1 8 "EEEO" := by
  have base : Path 145256 4 27236 1 8 "EEEO" := by
    unfold Path; decide +kernel
  rw [show X (r002_v j) = 145256+186624*j by unfold X r002_v; omega,
      show r002_M2 j = 27236+34992*j by rfl]
  exact liftAffine (z:=11664) base (by decide) (by decide) j

theorem r002_yv (j : Nat) : Path (Y (r002_v j)) 8 (r002_M3 j) 1 2 "EOEEEEEE" := by
  have base : Path 1307306 8 15320 1 2 "EOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r002_v j) = 1307306+1679616*j by unfold Y r002_v; omega,
      show r002_M3 j = 15320+19683*j by rfl]
  exact liftAffine (z:=6561) base (by decide) (by decide) j

theorem r002_ya (j : Nat) : Path (Y (r002_a j)) 6 (r002_M3 j) 2 38 "EOEEEO" := by
  have base : Path 108938 6 15320 2 38 "EOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r002_a j) = 108938+139968*j by unfold Y r002_a; omega,
      show r002_M3 j = 15320+19683*j by rfl]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem r002_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r002_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r002_xa j).1] at h1
  have xu : Converges (X (r002_u j)) := (converges_shift _ 0).mp (by rwa [(r002_xu j).1])
  have h2 := (converges_shift _ 0).mpr (r002_u_ok rem j xu)
  rw [(r002_yu j).1] at h2
  have xv : Converges (X (r002_v j)) := (converges_shift _ 4).mp (by rwa [(r002_xv j).1])
  have h3 := (converges_shift _ 8).mpr (r002_v_ok rem j xv)
  rw [(r002_yv j).1] at h3
  exact (converges_shift _ 6).mp (by rwa [(r002_ya j).1])

/-! Residue 6 modulo 64; original a ≡ 65 (mod 81). -/
def r006_a (j : Nat) := 4358+5184*j
def r006_u (j : Nat) := 17434+20736*j
def r006_v (j : Nat) := 15869572+18874368*j
def r006_M1 (j : Nat) := 13076+15552*j
def r006_M2 (j : Nat) := 595781+708588*j
def r006_M3 (j : Nat) := 117686+139968*j

theorem r006_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r006_u j) := by
  apply outside rem
  · exact ⟨2,4359+5184*j,by decide,by omega,by unfold r006_u; omega⟩
  · refine ⟨by unfold r006_u; omega,by unfold r006_u; omega,?_⟩
    unfold r006_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r006_u; omega

theorem r006_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r006_v j) := by
  apply outside rem
  · exact ⟨1,7934787+9437184*j,by decide,by omega,by unfold r006_v; omega⟩
  · refine ⟨by unfold r006_v; omega,by unfold r006_v; omega,?_⟩
    unfold r006_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r006_v; omega

theorem r006_xa (j : Nat) : Path (X (r006_a j)) 0 (r006_M1 j) 0 0 "" := by
  have base : Path 13076 0 13076 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r006_a j) = 13076+15552*j by unfold X r006_a; omega,
      show r006_M1 j = 13076+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r006_xu (j : Nat) : Path (X (r006_u j)) 2 (r006_M1 j) 0 0 "EE" := by
  have base : Path 52304 2 13076 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r006_u j) = 52304+62208*j by unfold X r006_u; omega,
      show r006_M1 j = 13076+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r006_yu (j : Nat) : Path (Y (r006_u j)) 6 (r006_M2 j) 4 206 "EOEOOO" := by
  have base : Path 470738 6 595781 4 206 "EOEOOO" := by
    unfold Path; decide +kernel
  rw [show Y (r006_u j) = 470738+559872*j by unfold Y r006_u; omega,
      show r006_M2 j = 595781+708588*j by rfl]
  exact liftAffine (z:=8748) base (by decide) (by decide) j

theorem r006_xv (j : Nat) : Path (X (r006_v j)) 19 (r006_M2 j) 8 30130 "EOOOEOEOEOEOOEEEEEE" := by
  have base : Path 47608718 19 595781 8 30130 "EOOOEOEOEOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r006_v j) = 47608718+56623104*j by unfold X r006_v; omega,
      show r006_M2 j = 595781+708588*j by rfl]
  exact liftAffine (z:=108) base (by decide) (by decide) j

theorem r006_yv (j : Nat) : Path (Y (r006_v j)) 15 (r006_M3 j) 2 28672 "EEEEEEEEEEEEOEO" := by
  have base : Path 428478464 15 117686 2 28672 "EEEEEEEEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r006_v j) = 428478464+509607936*j by unfold Y r006_v; omega,
      show r006_M3 j = 117686+139968*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r006_ya (j : Nat) : Path (Y (r006_a j)) 0 (r006_M3 j) 0 0 "" := by
  have base : Path 117686 0 117686 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r006_a j) = 117686+139968*j by unfold Y r006_a; omega,
      show r006_M3 j = 117686+139968*j by rfl]
  exact liftAffine (z:=139968) base (by decide) (by decide) j

theorem r006_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r006_a j) := by
  intro hx
  have h1 := (converges_shift _ 0).mpr hx
  rw [(r006_xa j).1] at h1
  have xu : Converges (X (r006_u j)) := (converges_shift _ 2).mp (by rwa [(r006_xu j).1])
  have h2 := (converges_shift _ 6).mpr (r006_u_ok rem j xu)
  rw [(r006_yu j).1] at h2
  have xv : Converges (X (r006_v j)) := (converges_shift _ 19).mp (by rwa [(r006_xv j).1])
  have h3 := (converges_shift _ 15).mpr (r006_v_ok rem j xv)
  rw [(r006_yv j).1] at h3
  exact (converges_shift _ 0).mp (by rwa [(r006_ya j).1])

/-! Residue 14 modulo 64; original a ≡ 65 (mod 81). -/
def r014_a (j : Nat) := 5006+5184*j
def r014_u (j : Nat) := 1251+1296*j
def r014_v (j : Nat) := 120162+124416*j
def r014_M1 (j : Nat) := 3755+3888*j
def r014_M2 (j : Nat) := 12674+13122*j
def r014_M3 (j : Nat) := 152081+157464*j

theorem r014_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r014_u j) := by
  apply outside rem
  · exact ⟨0,1253+1296*j,by decide,by omega,by unfold r014_u; omega⟩
  · refine ⟨by unfold r014_u; omega,by unfold r014_u; omega,?_⟩
    unfold r014_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r014_u; omega

theorem r014_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r014_v j) := by
  apply outside rem
  · exact ⟨2,30041+31104*j,by decide,by omega,by unfold r014_v; omega⟩
  · refine ⟨by unfold r014_v; omega,by unfold r014_v; omega,?_⟩
    unfold r014_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r014_v; omega

theorem r014_xa (j : Nat) : Path (X (r014_a j)) 2 (r014_M1 j) 0 0 "EE" := by
  have base : Path 15020 2 3755 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r014_a j) = 15020+15552*j by unfold X r014_a; omega,
      show r014_M1 j = 3755+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r014_xu (j : Nat) : Path (X (r014_u j)) 0 (r014_M1 j) 0 0 "" := by
  have base : Path 3755 0 3755 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r014_u j) = 3755+3888*j by unfold X r014_u; omega,
      show r014_M1 j = 3755+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r014_yu (j : Nat) : Path (Y (r014_u j)) 3 (r014_M2 j) 1 1 "OEE" := by
  have base : Path 33797 3 12674 1 1 "OEE" := by
    unfold Path; decide +kernel
  rw [show Y (r014_u j) = 33797+34992*j by unfold Y r014_u; omega,
      show r014_M2 j = 12674+13122*j by rfl]
  exact liftAffine (z:=4374) base (by decide) (by decide) j

theorem r014_xv (j : Nat) : Path (X (r014_v j)) 8 (r014_M2 j) 2 152 "EEEOEEEO" := by
  have base : Path 360488 8 12674 2 152 "EEEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r014_v j) = 360488+373248*j by unfold X r014_v; omega,
      show r014_M2 j = 12674+13122*j by rfl]
  exact liftAffine (z:=1458) base (by decide) (by decide) j

theorem r014_yv (j : Nat) : Path (Y (r014_v j)) 6 (r014_M3 j) 1 2 "EOEEEE" := by
  have base : Path 3244394 6 152081 1 2 "EOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r014_v j) = 3244394+3359232*j by unfold Y r014_v; omega,
      show r014_M3 j = 152081+157464*j by rfl]
  exact liftAffine (z:=52488) base (by decide) (by decide) j

theorem r014_ya (j : Nat) : Path (Y (r014_a j)) 3 (r014_M3 j) 2 10 "EOO" := by
  have base : Path 135182 3 152081 2 10 "EOO" := by
    unfold Path; decide +kernel
  rw [show Y (r014_a j) = 135182+139968*j by unfold Y r014_a; omega,
      show r014_M3 j = 152081+157464*j by rfl]
  exact liftAffine (z:=17496) base (by decide) (by decide) j

theorem r014_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r014_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r014_xa j).1] at h1
  have xu : Converges (X (r014_u j)) := (converges_shift _ 0).mp (by rwa [(r014_xu j).1])
  have h2 := (converges_shift _ 3).mpr (r014_u_ok rem j xu)
  rw [(r014_yu j).1] at h2
  have xv : Converges (X (r014_v j)) := (converges_shift _ 8).mp (by rwa [(r014_xv j).1])
  have h3 := (converges_shift _ 6).mpr (r014_v_ok rem j xv)
  rw [(r014_yv j).1] at h3
  exact (converges_shift _ 3).mp (by rwa [(r014_ya j).1])

/-! Residue 18 modulo 64; original a ≡ 65 (mod 81). -/
def r018_a (j : Nat) := 146+5184*j
def r018_u (j : Nat) := 64+2304*j
def r018_v (j : Nat) := 8352+294912*j
def r018_M1 (j : Nat) := 110+3888*j
def r018_M2 (j : Nat) := 62+2187*j
def r018_M3 (j : Nat) := 1115+39366*j

theorem r018_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r018_u j) := by
  apply outside rem
  · exact ⟨1,33+1152*j,by decide,by omega,by unfold r018_u; omega⟩
  · refine ⟨by unfold r018_u; omega,by unfold r018_u; omega,?_⟩
    unfold r018_u
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r018_u; omega

theorem r018_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r018_v j) := by
  apply outside rem
  · exact ⟨1,4177+147456*j,by decide,by omega,by unfold r018_v; omega⟩
  · refine ⟨by unfold r018_v; omega,by unfold r018_v; omega,?_⟩
    unfold r018_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r018_v; omega

theorem r018_xa (j : Nat) : Path (X (r018_a j)) 2 (r018_M1 j) 0 0 "EE" := by
  have base : Path 440 2 110 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r018_a j) = 440+15552*j by unfold X r018_a; omega,
      show r018_M1 j = 110+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r018_xu (j : Nat) : Path (X (r018_u j)) 4 (r018_M1 j) 2 14 "EOEO" := by
  have base : Path 194 4 110 2 14 "EOEO" := by
    unfold Path; decide +kernel
  rw [show X (r018_u j) = 194+6912*j by unfold X r018_u; omega,
      show r018_M1 j = 110+3888*j by rfl]
  exact liftAffine (z:=432) base (by decide) (by decide) j

theorem r018_yu (j : Nat) : Path (Y (r018_u j)) 8 (r018_M2 j) 2 140 "EEOEEEEO" := by
  have base : Path 1748 8 62 2 140 "EEOEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r018_u j) = 1748+62208*j by unfold Y r018_u; omega,
      show r018_M2 j = 62+2187*j by rfl]
  exact liftAffine (z:=243) base (by decide) (by decide) j

theorem r018_xv (j : Nat) : Path (X (r018_v j)) 15 (r018_M2 j) 4 1918 "EOEOEEEEOEOEEEE" := by
  have base : Path 25058 15 62 4 1918 "EOEOEEEEOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r018_v j) = 25058+884736*j by unfold X r018_v; omega,
      show r018_M2 j = 62+2187*j by rfl]
  exact liftAffine (z:=27) base (by decide) (by decide) j

theorem r018_yv (j : Nat) : Path (Y (r018_v j)) 14 (r018_M3 j) 4 716 "EEOEEOOOEEEEEE" := by
  have base : Path 225524 14 1115 4 716 "EEOEEOOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r018_v j) = 225524+7962624*j by unfold Y r018_v; omega,
      show r018_M3 j = 1115+39366*j by rfl]
  exact liftAffine (z:=486) base (by decide) (by decide) j

theorem r018_ya (j : Nat) : Path (Y (r018_a j)) 5 (r018_M3 j) 2 22 "EOEEO" := by
  have base : Path 3962 5 1115 2 22 "EOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r018_a j) = 3962+139968*j by unfold Y r018_a; omega,
      show r018_M3 j = 1115+39366*j by rfl]
  exact liftAffine (z:=4374) base (by decide) (by decide) j

theorem r018_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r018_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r018_xa j).1] at h1
  have xu : Converges (X (r018_u j)) := (converges_shift _ 4).mp (by rwa [(r018_xu j).1])
  have h2 := (converges_shift _ 8).mpr (r018_u_ok rem j xu)
  rw [(r018_yu j).1] at h2
  have xv : Converges (X (r018_v j)) := (converges_shift _ 15).mp (by rwa [(r018_xv j).1])
  have h3 := (converges_shift _ 14).mpr (r018_v_ok rem j xv)
  rw [(r018_yv j).1] at h3
  exact (converges_shift _ 5).mp (by rwa [(r018_ya j).1])

/-! Residue 22 modulo 64; original a ≡ 65 (mod 81). -/
def r022_a (j : Nat) := 470+5184*j
def r022_u (j : Nat) := 6690+73728*j
def r022_v (j : Nat) := 11298+124416*j
def r022_M1 (j : Nat) := 1412+15552*j
def r022_M2 (j : Nat) := 596+6561*j
def r022_M3 (j : Nat) := 14300+157464*j

theorem r022_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r022_u j) := by
  apply outside rem
  · exact ⟨2,1673+18432*j,by decide,by omega,by unfold r022_u; omega⟩
  · refine ⟨by unfold r022_u; omega,by unfold r022_u; omega,?_⟩
    unfold r022_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r022_u; omega

theorem r022_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r022_v j) := by
  apply outside rem
  · exact ⟨2,2825+31104*j,by decide,by omega,by unfold r022_v; omega⟩
  · refine ⟨by unfold r022_v; omega,by unfold r022_v; omega,?_⟩
    unfold r022_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r022_v; omega

theorem r022_xa (j : Nat) : Path (X (r022_a j)) 0 (r022_M1 j) 0 0 "" := by
  have base : Path 1412 0 1412 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r022_a j) = 1412+15552*j by unfold X r022_a; omega,
      show r022_M1 j = 1412+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r022_xu (j : Nat) : Path (X (r022_u j)) 7 (r022_M1 j) 2 88 "EEEOEEO" := by
  have base : Path 20072 7 1412 2 88 "EEEOEEO" := by
    unfold Path; decide +kernel
  rw [show X (r022_u j) = 20072+221184*j by unfold X r022_u; omega,
      show r022_M1 j = 1412+15552*j by rfl]
  exact liftAffine (z:=1728) base (by decide) (by decide) j

theorem r022_yu (j : Nat) : Path (Y (r022_u j)) 13 (r022_M2 j) 3 4882 "EOEEEEEEOEEEO" := by
  have base : Path 180650 13 596 3 4882 "EOEEEEEEOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r022_u j) = 180650+1990656*j by unfold Y r022_u; omega,
      show r022_M2 j = 596+6561*j by rfl]
  exact liftAffine (z:=243) base (by decide) (by decide) j

theorem r022_xv (j : Nat) : Path (X (r022_v j)) 9 (r022_M2 j) 2 88 "EEEOEEOEE" := by
  have base : Path 33896 9 596 2 88 "EEEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r022_v j) = 33896+373248*j by unfold X r022_v; omega,
      show r022_M2 j = 596+6561*j by rfl]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem r022_yv (j : Nat) : Path (Y (r022_v j)) 6 (r022_M3 j) 1 2 "EOEEEE" := by
  have base : Path 305066 6 14300 1 2 "EOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r022_v j) = 305066+3359232*j by unfold Y r022_v; omega,
      show r022_M3 j = 14300+157464*j by rfl]
  exact liftAffine (z:=52488) base (by decide) (by decide) j

theorem r022_ya (j : Nat) : Path (Y (r022_a j)) 3 (r022_M3 j) 2 10 "EOO" := by
  have base : Path 12710 3 14300 2 10 "EOO" := by
    unfold Path; decide +kernel
  rw [show Y (r022_a j) = 12710+139968*j by unfold Y r022_a; omega,
      show r022_M3 j = 14300+157464*j by rfl]
  exact liftAffine (z:=17496) base (by decide) (by decide) j

theorem r022_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r022_a j) := by
  intro hx
  have h1 := (converges_shift _ 0).mpr hx
  rw [(r022_xa j).1] at h1
  have xu : Converges (X (r022_u j)) := (converges_shift _ 7).mp (by rwa [(r022_xu j).1])
  have h2 := (converges_shift _ 13).mpr (r022_u_ok rem j xu)
  rw [(r022_yu j).1] at h2
  have xv : Converges (X (r022_v j)) := (converges_shift _ 9).mp (by rwa [(r022_xv j).1])
  have h3 := (converges_shift _ 6).mpr (r022_v_ok rem j xv)
  rw [(r022_yv j).1] at h3
  exact (converges_shift _ 3).mp (by rwa [(r022_ya j).1])

/-! Residue 30 modulo 64; original a ≡ 65 (mod 81). -/
def r030_a (j : Nat) := 1118+5184*j
def r030_u (j : Nat) := 372+1728*j
def r030_v (j : Nat) := 26850+124416*j
def r030_M1 (j : Nat) := 839+3888*j
def r030_M2 (j : Nat) := 944+4374*j
def r030_M3 (j : Nat) := 33983+157464*j

theorem r030_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r030_u j) := by
  apply outside rem
  · exact ⟨1,187+864*j,by decide,by omega,by unfold r030_u; omega⟩
  · refine ⟨by unfold r030_u; omega,by unfold r030_u; omega,?_⟩
    unfold r030_u
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r030_u; omega

theorem r030_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r030_v j) := by
  apply outside rem
  · exact ⟨2,6713+31104*j,by decide,by omega,by unfold r030_v; omega⟩
  · refine ⟨by unfold r030_v; omega,by unfold r030_v; omega,?_⟩
    unfold r030_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r030_v; omega

theorem r030_xa (j : Nat) : Path (X (r030_a j)) 2 (r030_M1 j) 0 0 "EE" := by
  have base : Path 3356 2 839 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r030_a j) = 3356+15552*j by unfold X r030_a; omega,
      show r030_M1 j = 839+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r030_xu (j : Nat) : Path (X (r030_u j)) 2 (r030_M1 j) 1 2 "EO" := by
  have base : Path 1118 2 839 1 2 "EO" := by
    unfold Path; decide +kernel
  rw [show X (r030_u j) = 1118+5184*j by unfold X r030_u; omega,
      show r030_M1 j = 839+3888*j by rfl]
  exact liftAffine (z:=1296) base (by decide) (by decide) j

theorem r030_yu (j : Nat) : Path (Y (r030_u j)) 5 (r030_M2 j) 1 16 "EEEEO" := by
  have base : Path 10064 5 944 1 16 "EEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r030_u j) = 10064+46656*j by unfold Y r030_u; omega,
      show r030_M2 j = 944+4374*j by rfl]
  exact liftAffine (z:=1458) base (by decide) (by decide) j

theorem r030_xv (j : Nat) : Path (X (r030_v j)) 8 (r030_M2 j) 1 8 "EEEOEEEE" := by
  have base : Path 80552 8 944 1 8 "EEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r030_v j) = 80552+373248*j by unfold X r030_v; omega,
      show r030_M2 j = 944+4374*j by rfl]
  exact liftAffine (z:=1458) base (by decide) (by decide) j

theorem r030_yv (j : Nat) : Path (Y (r030_v j)) 6 (r030_M3 j) 1 2 "EOEEEE" := by
  have base : Path 724970 6 33983 1 2 "EOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r030_v j) = 724970+3359232*j by unfold Y r030_v; omega,
      show r030_M3 j = 33983+157464*j by rfl]
  exact liftAffine (z:=52488) base (by decide) (by decide) j

theorem r030_ya (j : Nat) : Path (Y (r030_a j)) 3 (r030_M3 j) 2 10 "EOO" := by
  have base : Path 30206 3 33983 2 10 "EOO" := by
    unfold Path; decide +kernel
  rw [show Y (r030_a j) = 30206+139968*j by unfold Y r030_a; omega,
      show r030_M3 j = 33983+157464*j by rfl]
  exact liftAffine (z:=17496) base (by decide) (by decide) j

theorem r030_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r030_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r030_xa j).1] at h1
  have xu : Converges (X (r030_u j)) := (converges_shift _ 2).mp (by rwa [(r030_xu j).1])
  have h2 := (converges_shift _ 5).mpr (r030_u_ok rem j xu)
  rw [(r030_yu j).1] at h2
  have xv : Converges (X (r030_v j)) := (converges_shift _ 8).mp (by rwa [(r030_xv j).1])
  have h3 := (converges_shift _ 6).mpr (r030_v_ok rem j xv)
  rw [(r030_yv j).1] at h3
  exact (converges_shift _ 3).mp (by rwa [(r030_ya j).1])

/-! Residue 34 modulo 64; original a ≡ 65 (mod 81). -/
def r034_a (j : Nat) := 1442+5184*j
def r034_u (j : Nat) := 1708+6144*j
def r034_v (j : Nat) := 3844+13824*j
def r034_M1 (j : Nat) := 1082+3888*j
def r034_M2 (j : Nat) := 11534+41472*j
def r034_M3 (j : Nat) := 1826+6561*j

theorem r034_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r034_u j) := by
  apply outside rem
  · exact ⟨1,855+3072*j,by decide,by omega,by unfold r034_u; omega⟩
  · refine ⟨by unfold r034_u; omega,by unfold r034_u; omega,?_⟩
    unfold r034_u
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r034_u; omega

theorem r034_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r034_v j) := by
  apply outside rem
  · exact ⟨1,1923+6912*j,by decide,by omega,by unfold r034_v; omega⟩
  · refine ⟨by unfold r034_v; omega,by unfold r034_v; omega,?_⟩
    unfold r034_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r034_v; omega

theorem r034_xa (j : Nat) : Path (X (r034_a j)) 2 (r034_M1 j) 0 0 "EE" := by
  have base : Path 4328 2 1082 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r034_a j) = 4328+15552*j by unfold X r034_a; omega,
      show r034_M1 j = 1082+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r034_xu (j : Nat) : Path (X (r034_u j)) 7 (r034_M1 j) 3 94 "EOOEEEO" := by
  have base : Path 5126 7 1082 3 94 "EOOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r034_u j) = 5126+18432*j by unfold X r034_u; omega,
      show r034_M1 j = 1082+3888*j by rfl]
  exact liftAffine (z:=144) base (by decide) (by decide) j

theorem r034_yu (j : Nat) : Path (Y (r034_u j)) 2 (r034_M2 j) 0 0 "EE" := by
  have base : Path 46136 2 11534 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show Y (r034_u j) = 46136+165888*j by unfold Y r034_u; omega,
      show r034_M2 j = 11534+41472*j by rfl]
  exact liftAffine (z:=41472) base (by decide) (by decide) j

theorem r034_xv (j : Nat) : Path (X (r034_v j)) 0 (r034_M2 j) 0 0 "" := by
  have base : Path 11534 0 11534 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r034_v j) = 11534+41472*j by unfold X r034_v; omega,
      show r034_M2 j = 11534+41472*j by rfl]
  exact liftAffine (z:=41472) base (by decide) (by decide) j

theorem r034_yv (j : Nat) : Path (Y (r034_v j)) 9 (r034_M3 j) 2 640 "EEEEEEEOO" := by
  have base : Path 103808 9 1826 2 640 "EEEEEEEOO" := by
    unfold Path; decide +kernel
  rw [show Y (r034_v j) = 103808+373248*j by unfold Y r034_v; omega,
      show r034_M3 j = 1826+6561*j by rfl]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem r034_ya (j : Nat) : Path (Y (r034_a j)) 6 (r034_M3 j) 1 2 "EOEEEE" := by
  have base : Path 38954 6 1826 1 2 "EOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r034_a j) = 38954+139968*j by unfold Y r034_a; omega,
      show r034_M3 j = 1826+6561*j by rfl]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem r034_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r034_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r034_xa j).1] at h1
  have xu : Converges (X (r034_u j)) := (converges_shift _ 7).mp (by rwa [(r034_xu j).1])
  have h2 := (converges_shift _ 2).mpr (r034_u_ok rem j xu)
  rw [(r034_yu j).1] at h2
  have xv : Converges (X (r034_v j)) := (converges_shift _ 0).mp (by rwa [(r034_xv j).1])
  have h3 := (converges_shift _ 9).mpr (r034_v_ok rem j xv)
  rw [(r034_yv j).1] at h3
  exact (converges_shift _ 6).mp (by rwa [(r034_ya j).1])

/-! Residue 38 modulo 64; original a ≡ 65 (mod 81). -/
def r038_a (j : Nat) := 1766+5184*j
def r038_u (j : Nat) := 7066+20736*j
def r038_v (j : Nat) := 6432388+18874368*j
def r038_M1 (j : Nat) := 5300+15552*j
def r038_M2 (j : Nat) := 241487+708588*j
def r038_M3 (j : Nat) := 47702+139968*j

theorem r038_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r038_u j) := by
  apply outside rem
  · exact ⟨2,1767+5184*j,by decide,by omega,by unfold r038_u; omega⟩
  · refine ⟨by unfold r038_u; omega,by unfold r038_u; omega,?_⟩
    unfold r038_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r038_u; omega

theorem r038_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r038_v j) := by
  apply outside rem
  · exact ⟨1,3216195+9437184*j,by decide,by omega,by unfold r038_v; omega⟩
  · refine ⟨by unfold r038_v; omega,by unfold r038_v; omega,?_⟩
    unfold r038_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r038_v; omega

theorem r038_xa (j : Nat) : Path (X (r038_a j)) 0 (r038_M1 j) 0 0 "" := by
  have base : Path 5300 0 5300 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r038_a j) = 5300+15552*j by unfold X r038_a; omega,
      show r038_M1 j = 5300+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r038_xu (j : Nat) : Path (X (r038_u j)) 2 (r038_M1 j) 0 0 "EE" := by
  have base : Path 21200 2 5300 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r038_u j) = 21200+62208*j by unfold X r038_u; omega,
      show r038_M1 j = 5300+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r038_yu (j : Nat) : Path (Y (r038_u j)) 6 (r038_M2 j) 4 206 "EOEOOO" := by
  have base : Path 190802 6 241487 4 206 "EOEOOO" := by
    unfold Path; decide +kernel
  rw [show Y (r038_u j) = 190802+559872*j by unfold Y r038_u; omega,
      show r038_M2 j = 241487+708588*j by rfl]
  exact liftAffine (z:=8748) base (by decide) (by decide) j

theorem r038_xv (j : Nat) : Path (X (r038_v j)) 19 (r038_M2 j) 8 30130 "EOOOEOEOEOEOOEEEEEE" := by
  have base : Path 19297166 19 241487 8 30130 "EOOOEOEOEOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r038_v j) = 19297166+56623104*j by unfold X r038_v; omega,
      show r038_M2 j = 241487+708588*j by rfl]
  exact liftAffine (z:=108) base (by decide) (by decide) j

theorem r038_yv (j : Nat) : Path (Y (r038_v j)) 15 (r038_M3 j) 2 28672 "EEEEEEEEEEEEOEO" := by
  have base : Path 173674496 15 47702 2 28672 "EEEEEEEEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r038_v j) = 173674496+509607936*j by unfold Y r038_v; omega,
      show r038_M3 j = 47702+139968*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r038_ya (j : Nat) : Path (Y (r038_a j)) 0 (r038_M3 j) 0 0 "" := by
  have base : Path 47702 0 47702 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r038_a j) = 47702+139968*j by unfold Y r038_a; omega,
      show r038_M3 j = 47702+139968*j by rfl]
  exact liftAffine (z:=139968) base (by decide) (by decide) j

theorem r038_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r038_a j) := by
  intro hx
  have h1 := (converges_shift _ 0).mpr hx
  rw [(r038_xa j).1] at h1
  have xu : Converges (X (r038_u j)) := (converges_shift _ 2).mp (by rwa [(r038_xu j).1])
  have h2 := (converges_shift _ 6).mpr (r038_u_ok rem j xu)
  rw [(r038_yu j).1] at h2
  have xv : Converges (X (r038_v j)) := (converges_shift _ 19).mp (by rwa [(r038_xv j).1])
  have h3 := (converges_shift _ 15).mpr (r038_v_ok rem j xv)
  rw [(r038_yv j).1] at h3
  exact (converges_shift _ 0).mp (by rwa [(r038_ya j).1])

/-! Residue 42 modulo 64; original a ≡ 65 (mod 81). -/
def r042_a (j : Nat) := 2090+5184*j
def r042_u (j : Nat) := 522+1296*j
def r042_v (j : Nat) := 118944+294912*j
def r042_M1 (j : Nat) := 1568+3888*j
def r042_M2 (j : Nat) := 14114+34992*j
def r042_M3 (j : Nat) := 23816+59049*j

theorem r042_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r042_u j) := by
  apply outside rem
  · exact ⟨2,131+324*j,by decide,by omega,by unfold r042_u; omega⟩
  · refine ⟨by unfold r042_u; omega,by unfold r042_u; omega,?_⟩
    unfold r042_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r042_u; omega

theorem r042_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r042_v j) := by
  apply outside rem
  · exact ⟨1,59473+147456*j,by decide,by omega,by unfold r042_v; omega⟩
  · refine ⟨by unfold r042_v; omega,by unfold r042_v; omega,?_⟩
    unfold r042_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r042_v; omega

theorem r042_xa (j : Nat) : Path (X (r042_a j)) 2 (r042_M1 j) 0 0 "EE" := by
  have base : Path 6272 2 1568 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r042_a j) = 6272+15552*j by unfold X r042_a; omega,
      show r042_M1 j = 1568+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r042_xu (j : Nat) : Path (X (r042_u j)) 0 (r042_M1 j) 0 0 "" := by
  have base : Path 1568 0 1568 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r042_u j) = 1568+3888*j by unfold X r042_u; omega,
      show r042_M1 j = 1568+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r042_yu (j : Nat) : Path (Y (r042_u j)) 0 (r042_M2 j) 0 0 "" := by
  have base : Path 14114 0 14114 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r042_u j) = 14114+34992*j by unfold Y r042_u; omega,
      show r042_M2 j = 14114+34992*j by rfl]
  exact liftAffine (z:=34992) base (by decide) (by decide) j

theorem r042_xv (j : Nat) : Path (X (r042_v j)) 11 (r042_M2 j) 4 1918 "EOEOEEEEOEO" := by
  have base : Path 356834 11 14114 4 1918 "EOEOEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show X (r042_v j) = 356834+884736*j by unfold X r042_v; omega,
      show r042_M2 j = 14114+34992*j by rfl]
  exact liftAffine (z:=432) base (by decide) (by decide) j

theorem r042_yv (j : Nat) : Path (Y (r042_v j)) 15 (r042_M3 j) 5 6244 "EEOEEOOOEEEEOEE" := by
  have base : Path 3211508 15 23816 5 6244 "EEOEEOOOEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (r042_v j) = 3211508+7962624*j by unfold Y r042_v; omega,
      show r042_M3 j = 23816+59049*j by rfl]
  exact liftAffine (z:=243) base (by decide) (by decide) j

theorem r042_ya (j : Nat) : Path (Y (r042_a j)) 6 (r042_M3 j) 3 74 "EOEOEO" := by
  have base : Path 56450 6 23816 3 74 "EOEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r042_a j) = 56450+139968*j by unfold Y r042_a; omega,
      show r042_M3 j = 23816+59049*j by rfl]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem r042_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r042_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r042_xa j).1] at h1
  have xu : Converges (X (r042_u j)) := (converges_shift _ 0).mp (by rwa [(r042_xu j).1])
  have h2 := (converges_shift _ 0).mpr (r042_u_ok rem j xu)
  rw [(r042_yu j).1] at h2
  have xv : Converges (X (r042_v j)) := (converges_shift _ 11).mp (by rwa [(r042_xv j).1])
  have h3 := (converges_shift _ 15).mpr (r042_v_ok rem j xv)
  rw [(r042_yv j).1] at h3
  exact (converges_shift _ 6).mp (by rwa [(r042_ya j).1])

/-! Residue 46 modulo 64; original a ≡ 65 (mod 81). -/
def r046_a (j : Nat) := 2414+5184*j
def r046_u (j : Nat) := 603+1296*j
def r046_v (j : Nat) := 57954+124416*j
def r046_M1 (j : Nat) := 1811+3888*j
def r046_M2 (j : Nat) := 6113+13122*j
def r046_M3 (j : Nat) := 73349+157464*j

theorem r046_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r046_u j) := by
  apply outside rem
  · exact ⟨0,605+1296*j,by decide,by omega,by unfold r046_u; omega⟩
  · refine ⟨by unfold r046_u; omega,by unfold r046_u; omega,?_⟩
    unfold r046_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r046_u; omega

theorem r046_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r046_v j) := by
  apply outside rem
  · exact ⟨2,14489+31104*j,by decide,by omega,by unfold r046_v; omega⟩
  · refine ⟨by unfold r046_v; omega,by unfold r046_v; omega,?_⟩
    unfold r046_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r046_v; omega

theorem r046_xa (j : Nat) : Path (X (r046_a j)) 2 (r046_M1 j) 0 0 "EE" := by
  have base : Path 7244 2 1811 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r046_a j) = 7244+15552*j by unfold X r046_a; omega,
      show r046_M1 j = 1811+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r046_xu (j : Nat) : Path (X (r046_u j)) 0 (r046_M1 j) 0 0 "" := by
  have base : Path 1811 0 1811 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r046_u j) = 1811+3888*j by unfold X r046_u; omega,
      show r046_M1 j = 1811+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r046_yu (j : Nat) : Path (Y (r046_u j)) 3 (r046_M2 j) 1 1 "OEE" := by
  have base : Path 16301 3 6113 1 1 "OEE" := by
    unfold Path; decide +kernel
  rw [show Y (r046_u j) = 16301+34992*j by unfold Y r046_u; omega,
      show r046_M2 j = 6113+13122*j by rfl]
  exact liftAffine (z:=4374) base (by decide) (by decide) j

theorem r046_xv (j : Nat) : Path (X (r046_v j)) 8 (r046_M2 j) 2 152 "EEEOEEEO" := by
  have base : Path 173864 8 6113 2 152 "EEEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r046_v j) = 173864+373248*j by unfold X r046_v; omega,
      show r046_M2 j = 6113+13122*j by rfl]
  exact liftAffine (z:=1458) base (by decide) (by decide) j

theorem r046_yv (j : Nat) : Path (Y (r046_v j)) 6 (r046_M3 j) 1 2 "EOEEEE" := by
  have base : Path 1564778 6 73349 1 2 "EOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r046_v j) = 1564778+3359232*j by unfold Y r046_v; omega,
      show r046_M3 j = 73349+157464*j by rfl]
  exact liftAffine (z:=52488) base (by decide) (by decide) j

theorem r046_ya (j : Nat) : Path (Y (r046_a j)) 3 (r046_M3 j) 2 10 "EOO" := by
  have base : Path 65198 3 73349 2 10 "EOO" := by
    unfold Path; decide +kernel
  rw [show Y (r046_a j) = 65198+139968*j by unfold Y r046_a; omega,
      show r046_M3 j = 73349+157464*j by rfl]
  exact liftAffine (z:=17496) base (by decide) (by decide) j

theorem r046_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r046_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r046_xa j).1] at h1
  have xu : Converges (X (r046_u j)) := (converges_shift _ 0).mp (by rwa [(r046_xu j).1])
  have h2 := (converges_shift _ 3).mpr (r046_u_ok rem j xu)
  rw [(r046_yu j).1] at h2
  have xv : Converges (X (r046_v j)) := (converges_shift _ 8).mp (by rwa [(r046_xv j).1])
  have h3 := (converges_shift _ 6).mpr (r046_v_ok rem j xv)
  rw [(r046_yv j).1] at h3
  exact (converges_shift _ 3).mp (by rwa [(r046_ya j).1])

/-! Residue 50 modulo 64; original a ≡ 65 (mod 81). -/
def r050_a (j : Nat) := 2738+5184*j
def r050_u (j : Nat) := 29218+55296*j
def r050_v (j : Nat) := 155808+294912*j
def r050_M1 (j : Nat) := 1541+2916*j
def r050_M2 (j : Nat) := 3467+6561*j
def r050_M3 (j : Nat) := 20798+39366*j

theorem r050_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r050_u j) := by
  apply outside rem
  · exact ⟨2,7305+13824*j,by decide,by omega,by unfold r050_u; omega⟩
  · refine ⟨by unfold r050_u; omega,by unfold r050_u; omega,?_⟩
    unfold r050_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r050_u; omega

theorem r050_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r050_v j) := by
  apply outside rem
  · exact ⟨1,77905+147456*j,by decide,by omega,by unfold r050_v; omega⟩
  · refine ⟨by unfold r050_v; omega,by unfold r050_v; omega,?_⟩
    unfold r050_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r050_v; omega

theorem r050_xa (j : Nat) : Path (X (r050_a j)) 4 (r050_M1 j) 1 8 "EEEO" := by
  have base : Path 8216 4 1541 1 8 "EEEO" := by
    unfold Path; decide +kernel
  rw [show X (r050_a j) = 8216+15552*j by unfold X r050_a; omega,
      show r050_M1 j = 1541+2916*j by rfl]
  exact liftAffine (z:=972) base (by decide) (by decide) j

theorem r050_xu (j : Nat) : Path (X (r050_u j)) 9 (r050_M1 j) 2 88 "EEEOEEOEE" := by
  have base : Path 87656 9 1541 2 88 "EEEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (r050_u j) = 87656+165888*j by unfold X r050_u; omega,
      show r050_M1 j = 1541+2916*j by rfl]
  exact liftAffine (z:=324) base (by decide) (by decide) j

theorem r050_yu (j : Nat) : Path (Y (r050_u j)) 11 (r050_M2 j) 2 262 "EOEEEEEEOEE" := by
  have base : Path 788906 11 3467 2 262 "EOEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (r050_u j) = 788906+1492992*j by unfold Y r050_u; omega,
      show r050_M2 j = 3467+6561*j by rfl]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem r050_xv (j : Nat) : Path (X (r050_v j)) 15 (r050_M2 j) 5 22138 "EOEOEEEEOEOEEEO" := by
  have base : Path 467426 15 3467 5 22138 "EOEOEEEEOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r050_v j) = 467426+884736*j by unfold X r050_v; omega,
      show r050_M2 j = 3467+6561*j by rfl]
  exact liftAffine (z:=27) base (by decide) (by decide) j

theorem r050_yv (j : Nat) : Path (Y (r050_v j)) 14 (r050_M3 j) 4 716 "EEOEEOOOEEEEEE" := by
  have base : Path 4206836 14 20798 4 716 "EEOEEOOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r050_v j) = 4206836+7962624*j by unfold Y r050_v; omega,
      show r050_M3 j = 20798+39366*j by rfl]
  exact liftAffine (z:=486) base (by decide) (by decide) j

theorem r050_ya (j : Nat) : Path (Y (r050_a j)) 5 (r050_M3 j) 2 22 "EOEEO" := by
  have base : Path 73946 5 20798 2 22 "EOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r050_a j) = 73946+139968*j by unfold Y r050_a; omega,
      show r050_M3 j = 20798+39366*j by rfl]
  exact liftAffine (z:=4374) base (by decide) (by decide) j

theorem r050_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r050_a j) := by
  intro hx
  have h1 := (converges_shift _ 4).mpr hx
  rw [(r050_xa j).1] at h1
  have xu : Converges (X (r050_u j)) := (converges_shift _ 9).mp (by rwa [(r050_xu j).1])
  have h2 := (converges_shift _ 11).mpr (r050_u_ok rem j xu)
  rw [(r050_yu j).1] at h2
  have xv : Converges (X (r050_v j)) := (converges_shift _ 15).mp (by rwa [(r050_xv j).1])
  have h3 := (converges_shift _ 14).mpr (r050_v_ok rem j xv)
  rw [(r050_yv j).1] at h3
  exact (converges_shift _ 5).mp (by rwa [(r050_ya j).1])

/-! Residue 54 modulo 64; original a ≡ 65 (mod 81). -/
def r054_a (j : Nat) := 3062+5184*j
def r054_u (j : Nat) := 12250+20736*j
def r054_v (j : Nat) := 11150980+18874368*j
def r054_M1 (j : Nat) := 9188+15552*j
def r054_M2 (j : Nat) := 418634+708588*j
def r054_M3 (j : Nat) := 82694+139968*j

theorem r054_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r054_u j) := by
  apply outside rem
  · exact ⟨2,3063+5184*j,by decide,by omega,by unfold r054_u; omega⟩
  · refine ⟨by unfold r054_u; omega,by unfold r054_u; omega,?_⟩
    unfold r054_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r054_u; omega

theorem r054_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r054_v j) := by
  apply outside rem
  · exact ⟨1,5575491+9437184*j,by decide,by omega,by unfold r054_v; omega⟩
  · refine ⟨by unfold r054_v; omega,by unfold r054_v; omega,?_⟩
    unfold r054_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r054_v; omega

theorem r054_xa (j : Nat) : Path (X (r054_a j)) 0 (r054_M1 j) 0 0 "" := by
  have base : Path 9188 0 9188 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r054_a j) = 9188+15552*j by unfold X r054_a; omega,
      show r054_M1 j = 9188+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r054_xu (j : Nat) : Path (X (r054_u j)) 2 (r054_M1 j) 0 0 "EE" := by
  have base : Path 36752 2 9188 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r054_u j) = 36752+62208*j by unfold X r054_u; omega,
      show r054_M1 j = 9188+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r054_yu (j : Nat) : Path (Y (r054_u j)) 6 (r054_M2 j) 4 206 "EOEOOO" := by
  have base : Path 330770 6 418634 4 206 "EOEOOO" := by
    unfold Path; decide +kernel
  rw [show Y (r054_u j) = 330770+559872*j by unfold Y r054_u; omega,
      show r054_M2 j = 418634+708588*j by rfl]
  exact liftAffine (z:=8748) base (by decide) (by decide) j

theorem r054_xv (j : Nat) : Path (X (r054_v j)) 19 (r054_M2 j) 8 30130 "EOOOEOEOEOEOOEEEEEE" := by
  have base : Path 33452942 19 418634 8 30130 "EOOOEOEOEOEOOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r054_v j) = 33452942+56623104*j by unfold X r054_v; omega,
      show r054_M2 j = 418634+708588*j by rfl]
  exact liftAffine (z:=108) base (by decide) (by decide) j

theorem r054_yv (j : Nat) : Path (Y (r054_v j)) 15 (r054_M3 j) 2 28672 "EEEEEEEEEEEEOEO" := by
  have base : Path 301076480 15 82694 2 28672 "EEEEEEEEEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r054_v j) = 301076480+509607936*j by unfold Y r054_v; omega,
      show r054_M3 j = 82694+139968*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r054_ya (j : Nat) : Path (Y (r054_a j)) 0 (r054_M3 j) 0 0 "" := by
  have base : Path 82694 0 82694 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r054_a j) = 82694+139968*j by unfold Y r054_a; omega,
      show r054_M3 j = 82694+139968*j by rfl]
  exact liftAffine (z:=139968) base (by decide) (by decide) j

theorem r054_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r054_a j) := by
  intro hx
  have h1 := (converges_shift _ 0).mpr hx
  rw [(r054_xa j).1] at h1
  have xu : Converges (X (r054_u j)) := (converges_shift _ 2).mp (by rwa [(r054_xu j).1])
  have h2 := (converges_shift _ 6).mpr (r054_u_ok rem j xu)
  rw [(r054_yu j).1] at h2
  have xv : Converges (X (r054_v j)) := (converges_shift _ 19).mp (by rwa [(r054_xv j).1])
  have h3 := (converges_shift _ 15).mpr (r054_v_ok rem j xv)
  rw [(r054_yv j).1] at h3
  exact (converges_shift _ 0).mp (by rwa [(r054_ya j).1])

/-! Residue 62 modulo 64; original a ≡ 65 (mod 81). -/
def r062_a (j : Nat) := 3710+5184*j
def r062_u (j : Nat) := 1236+1728*j
def r062_v (j : Nat) := 89058+124416*j
def r062_M1 (j : Nat) := 2783+3888*j
def r062_M2 (j : Nat) := 3131+4374*j
def r062_M3 (j : Nat) := 112715+157464*j

theorem r062_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r062_u j) := by
  apply outside rem
  · exact ⟨1,619+864*j,by decide,by omega,by unfold r062_u; omega⟩
  · refine ⟨by unfold r062_u; omega,by unfold r062_u; omega,?_⟩
    unfold r062_u
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r062_u; omega

theorem r062_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r062_v j) := by
  apply outside rem
  · exact ⟨2,22265+31104*j,by decide,by omega,by unfold r062_v; omega⟩
  · refine ⟨by unfold r062_v; omega,by unfold r062_v; omega,?_⟩
    unfold r062_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r062_v; omega

theorem r062_xa (j : Nat) : Path (X (r062_a j)) 2 (r062_M1 j) 0 0 "EE" := by
  have base : Path 11132 2 2783 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r062_a j) = 11132+15552*j by unfold X r062_a; omega,
      show r062_M1 j = 2783+3888*j by rfl]
  exact liftAffine (z:=3888) base (by decide) (by decide) j

theorem r062_xu (j : Nat) : Path (X (r062_u j)) 2 (r062_M1 j) 1 2 "EO" := by
  have base : Path 3710 2 2783 1 2 "EO" := by
    unfold Path; decide +kernel
  rw [show X (r062_u j) = 3710+5184*j by unfold X r062_u; omega,
      show r062_M1 j = 2783+3888*j by rfl]
  exact liftAffine (z:=1296) base (by decide) (by decide) j

theorem r062_yu (j : Nat) : Path (Y (r062_u j)) 5 (r062_M2 j) 1 16 "EEEEO" := by
  have base : Path 33392 5 3131 1 16 "EEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r062_u j) = 33392+46656*j by unfold Y r062_u; omega,
      show r062_M2 j = 3131+4374*j by rfl]
  exact liftAffine (z:=1458) base (by decide) (by decide) j

theorem r062_xv (j : Nat) : Path (X (r062_v j)) 8 (r062_M2 j) 1 8 "EEEOEEEE" := by
  have base : Path 267176 8 3131 1 8 "EEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r062_v j) = 267176+373248*j by unfold X r062_v; omega,
      show r062_M2 j = 3131+4374*j by rfl]
  exact liftAffine (z:=1458) base (by decide) (by decide) j

theorem r062_yv (j : Nat) : Path (Y (r062_v j)) 6 (r062_M3 j) 1 2 "EOEEEE" := by
  have base : Path 2404586 6 112715 1 2 "EOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r062_v j) = 2404586+3359232*j by unfold Y r062_v; omega,
      show r062_M3 j = 112715+157464*j by rfl]
  exact liftAffine (z:=52488) base (by decide) (by decide) j

theorem r062_ya (j : Nat) : Path (Y (r062_a j)) 3 (r062_M3 j) 2 10 "EOO" := by
  have base : Path 100190 3 112715 2 10 "EOO" := by
    unfold Path; decide +kernel
  rw [show Y (r062_a j) = 100190+139968*j by unfold Y r062_a; omega,
      show r062_M3 j = 112715+157464*j by rfl]
  exact liftAffine (z:=17496) base (by decide) (by decide) j

theorem r062_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r062_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r062_xa j).1] at h1
  have xu : Converges (X (r062_u j)) := (converges_shift _ 2).mp (by rwa [(r062_xu j).1])
  have h2 := (converges_shift _ 5).mpr (r062_u_ok rem j xu)
  rw [(r062_yu j).1] at h2
  have xv : Converges (X (r062_v j)) := (converges_shift _ 8).mp (by rwa [(r062_xv j).1])
  have h3 := (converges_shift _ 6).mpr (r062_v_ok rem j xv)
  rw [(r062_yv j).1] at h3
  exact (converges_shift _ 3).mp (by rwa [(r062_ya j).1])

/-! Residue 10 modulo 128; original a ≡ 65 (mod 81). -/
def r010_a (j : Nat) := 9866+10368*j
def r010_u (j : Nat) := 2466+2592*j
def r010_v (j : Nat) := 140328+147456*j
def r010_M1 (j : Nat) := 7400+7776*j
def r010_M2 (j : Nat) := 66602+69984*j
def r010_M3 (j : Nat) := 56195+59049*j

theorem r010_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r010_u j) := by
  apply outside rem
  · exact ⟨2,617+648*j,by decide,by omega,by unfold r010_u; omega⟩
  · refine ⟨by unfold r010_u; omega,by unfold r010_u; omega,?_⟩
    unfold r010_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r010_u; omega

theorem r010_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r010_v j) := by
  apply outside rem
  · exact ⟨1,70165+73728*j,by decide,by omega,by unfold r010_v; omega⟩
  · refine ⟨by unfold r010_v; omega,by unfold r010_v; omega,?_⟩
    unfold r010_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r010_v; omega

theorem r010_xa (j : Nat) : Path (X (r010_a j)) 2 (r010_M1 j) 0 0 "EE" := by
  have base : Path 29600 2 7400 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r010_a j) = 29600+31104*j by unfold X r010_a; omega,
      show r010_M1 j = 7400+7776*j by rfl]
  exact liftAffine (z:=7776) base (by decide) (by decide) j

theorem r010_xu (j : Nat) : Path (X (r010_u j)) 0 (r010_M1 j) 0 0 "" := by
  have base : Path 7400 0 7400 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r010_u j) = 7400+7776*j by unfold X r010_u; omega,
      show r010_M1 j = 7400+7776*j by rfl]
  exact liftAffine (z:=7776) base (by decide) (by decide) j

theorem r010_yu (j : Nat) : Path (Y (r010_u j)) 0 (r010_M2 j) 0 0 "" := by
  have base : Path 66602 0 66602 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r010_u j) = 66602+69984*j by unfold Y r010_u; omega,
      show r010_M2 j = 66602+69984*j by rfl]
  exact liftAffine (z:=69984) base (by decide) (by decide) j

theorem r010_xv (j : Nat) : Path (X (r010_v j)) 9 (r010_M2 j) 4 358 "EOEEOOOEE" := by
  have base : Path 420986 9 66602 4 358 "EOEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (r010_v j) = 420986+442368*j by unfold X r010_v; omega,
      show r010_M2 j = 66602+69984*j by rfl]
  exact liftAffine (z:=864) base (by decide) (by decide) j

theorem r010_yv (j : Nat) : Path (Y (r010_v j)) 14 (r010_M3 j) 5 2012 "EEOOEEOOEOEEEE" := by
  have base : Path 3788876 14 56195 5 2012 "EEOOEEOOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r010_v j) = 3788876+3981312*j by unfold Y r010_v; omega,
      show r010_M3 j = 56195+59049*j by rfl]
  exact liftAffine (z:=243) base (by decide) (by decide) j

theorem r010_ya (j : Nat) : Path (Y (r010_a j)) 7 (r010_M3 j) 3 106 "EOEOEEO" := by
  have base : Path 266402 7 56195 3 106 "EOEOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r010_a j) = 266402+279936*j by unfold Y r010_a; omega,
      show r010_M3 j = 56195+59049*j by rfl]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem r010_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r010_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r010_xa j).1] at h1
  have xu : Converges (X (r010_u j)) := (converges_shift _ 0).mp (by rwa [(r010_xu j).1])
  have h2 := (converges_shift _ 0).mpr (r010_u_ok rem j xu)
  rw [(r010_yu j).1] at h2
  have xv : Converges (X (r010_v j)) := (converges_shift _ 9).mp (by rwa [(r010_xv j).1])
  have h3 := (converges_shift _ 14).mpr (r010_v_ok rem j xv)
  rw [(r010_yv j).1] at h3
  exact (converges_shift _ 7).mp (by rwa [(r010_ya j).1])

/-! Residue 26 modulo 128; original a ≡ 65 (mod 81). -/
def r026_a (j : Nat) := 794+10368*j
def r026_u (j : Nat) := 352+4608*j
def r026_v (j : Nat) := 4768+62208*j
def r026_M1 (j : Nat) := 596+7776*j
def r026_M2 (j : Nat) := 503+6561*j
def r026_M3 (j : Nat) := 12071+157464*j

theorem r026_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r026_u j) := by
  apply outside rem
  · exact ⟨1,177+2304*j,by decide,by omega,by unfold r026_u; omega⟩
  · refine ⟨by unfold r026_u; omega,by unfold r026_u; omega,?_⟩
    unfold r026_u
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r026_u; omega

theorem r026_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r026_v j) := by
  apply outside rem
  · exact ⟨1,2385+31104*j,by decide,by omega,by unfold r026_v; omega⟩
  · refine ⟨by unfold r026_v; omega,by unfold r026_v; omega,?_⟩
    unfold r026_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r026_v; omega

theorem r026_xa (j : Nat) : Path (X (r026_a j)) 2 (r026_M1 j) 0 0 "EE" := by
  have base : Path 2384 2 596 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r026_a j) = 2384+31104*j by unfold X r026_a; omega,
      show r026_M1 j = 596+7776*j by rfl]
  exact liftAffine (z:=7776) base (by decide) (by decide) j

theorem r026_xu (j : Nat) : Path (X (r026_u j)) 4 (r026_M1 j) 2 14 "EOEO" := by
  have base : Path 1058 4 596 2 14 "EOEO" := by
    unfold Path; decide +kernel
  rw [show X (r026_u j) = 1058+13824*j by unfold X r026_u; omega,
      show r026_M1 j = 596+7776*j by rfl]
  exact liftAffine (z:=864) base (by decide) (by decide) j

theorem r026_yu (j : Nat) : Path (Y (r026_u j)) 9 (r026_M2 j) 3 388 "EEOEEOEEO" := by
  have base : Path 9524 9 503 3 388 "EEOEEOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r026_u j) = 9524+124416*j by unfold Y r026_u; omega,
      show r026_M2 j = 503+6561*j by rfl]
  exact liftAffine (z:=243) base (by decide) (by decide) j

theorem r026_xv (j : Nat) : Path (X (r026_v j)) 8 (r026_M2 j) 2 14 "EOEOEEEE" := by
  have base : Path 14306 8 503 2 14 "EOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r026_v j) = 14306+186624*j by unfold X r026_v; omega,
      show r026_M2 j = 503+6561*j by rfl]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem r026_yv (j : Nat) : Path (Y (r026_v j)) 5 (r026_M3 j) 1 4 "EEOEE" := by
  have base : Path 128756 5 12071 1 4 "EEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (r026_v j) = 128756+1679616*j by unfold Y r026_v; omega,
      show r026_M3 j = 12071+157464*j by rfl]
  exact liftAffine (z:=52488) base (by decide) (by decide) j

theorem r026_ya (j : Nat) : Path (Y (r026_a j)) 4 (r026_M3 j) 2 14 "EOEO" := by
  have base : Path 21458 4 12071 2 14 "EOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r026_a j) = 21458+279936*j by unfold Y r026_a; omega,
      show r026_M3 j = 12071+157464*j by rfl]
  exact liftAffine (z:=17496) base (by decide) (by decide) j

theorem r026_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r026_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r026_xa j).1] at h1
  have xu : Converges (X (r026_u j)) := (converges_shift _ 4).mp (by rwa [(r026_xu j).1])
  have h2 := (converges_shift _ 9).mpr (r026_u_ok rem j xu)
  rw [(r026_yu j).1] at h2
  have xv : Converges (X (r026_v j)) := (converges_shift _ 8).mp (by rwa [(r026_xv j).1])
  have h3 := (converges_shift _ 5).mpr (r026_v_ok rem j xv)
  rw [(r026_yv j).1] at h3
  exact (converges_shift _ 4).mp (by rwa [(r026_ya j).1])

/-! Residue 58 modulo 128; original a ≡ 65 (mod 81). -/
def r058_a (j : Nat) := 3386+10368*j
def r058_u (j : Nat) := 846+2592*j
def r058_v (j : Nat) := 48166+147456*j
def r058_M1 (j : Nat) := 2540+7776*j
def r058_M2 (j : Nat) := 22862+69984*j
def r058_M3 (j : Nat) := 19289+59049*j

theorem r058_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r058_u j) := by
  apply outside rem
  · exact ⟨4,53+162*j,by decide,by omega,by unfold r058_u; omega⟩
  · refine ⟨by unfold r058_u; omega,by unfold r058_u; omega,?_⟩
    unfold r058_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r058_u; omega

theorem r058_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r058_v j) := by
  apply outside rem
  · exact ⟨3,6021+18432*j,by decide,by omega,by unfold r058_v; omega⟩
  · refine ⟨by unfold r058_v; omega,by unfold r058_v; omega,?_⟩
    unfold r058_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r058_v; omega

theorem r058_xa (j : Nat) : Path (X (r058_a j)) 2 (r058_M1 j) 0 0 "EE" := by
  have base : Path 10160 2 2540 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r058_a j) = 10160+31104*j by unfold X r058_a; omega,
      show r058_M1 j = 2540+7776*j by rfl]
  exact liftAffine (z:=7776) base (by decide) (by decide) j

theorem r058_xu (j : Nat) : Path (X (r058_u j)) 0 (r058_M1 j) 0 0 "" := by
  have base : Path 2540 0 2540 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r058_u j) = 2540+7776*j by unfold X r058_u; omega,
      show r058_M1 j = 2540+7776*j by rfl]
  exact liftAffine (z:=7776) base (by decide) (by decide) j

theorem r058_yu (j : Nat) : Path (Y (r058_u j)) 0 (r058_M2 j) 0 0 "" := by
  have base : Path 22862 0 22862 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r058_u j) = 22862+69984*j by unfold Y r058_u; omega,
      show r058_M2 j = 22862+69984*j by rfl]
  exact liftAffine (z:=69984) base (by decide) (by decide) j

theorem r058_xv (j : Nat) : Path (X (r058_v j)) 9 (r058_M2 j) 4 844 "EEOEEOOEO" := by
  have base : Path 144500 9 22862 4 844 "EEOEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (r058_v j) = 144500+442368*j by unfold X r058_v; omega,
      show r058_M2 j = 22862+69984*j by rfl]
  exact liftAffine (z:=864) base (by decide) (by decide) j

theorem r058_yv (j : Nat) : Path (Y (r058_v j)) 14 (r058_M3 j) 5 8990 "EOOEOEEOEEEEEO" := by
  have base : Path 1300502 14 19289 5 8990 "EOOEOEEOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r058_v j) = 1300502+3981312*j by unfold Y r058_v; omega,
      show r058_M3 j = 19289+59049*j by rfl]
  exact liftAffine (z:=243) base (by decide) (by decide) j

theorem r058_ya (j : Nat) : Path (Y (r058_a j)) 7 (r058_M3 j) 3 58 "EOEOOEE" := by
  have base : Path 91442 7 19289 3 58 "EOEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (r058_a j) = 91442+279936*j by unfold Y r058_a; omega,
      show r058_M3 j = 19289+59049*j by rfl]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem r058_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r058_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r058_xa j).1] at h1
  have xu : Converges (X (r058_u j)) := (converges_shift _ 0).mp (by rwa [(r058_xu j).1])
  have h2 := (converges_shift _ 0).mpr (r058_u_ok rem j xu)
  rw [(r058_yu j).1] at h2
  have xv : Converges (X (r058_v j)) := (converges_shift _ 9).mp (by rwa [(r058_xv j).1])
  have h3 := (converges_shift _ 14).mpr (r058_v_ok rem j xv)
  rw [(r058_yv j).1] at h3
  exact (converges_shift _ 7).mp (by rwa [(r058_ya j).1])

/-! Residue 90 modulo 128; original a ≡ 65 (mod 81). -/
def r090_a (j : Nat) := 5978+10368*j
def r090_u (j : Nat) := 1494+2592*j
def r090_v (j : Nat) := 35872+62208*j
def r090_M1 (j : Nat) := 4484+7776*j
def r090_M2 (j : Nat) := 11351+19683*j
def r090_M3 (j : Nat) := 90803+157464*j

theorem r090_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r090_u j) := by
  apply outside rem
  · exact ⟨3,187+324*j,by decide,by omega,by unfold r090_u; omega⟩
  · refine ⟨by unfold r090_u; omega,by unfold r090_u; omega,?_⟩
    unfold r090_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r090_u; omega

theorem r090_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r090_v j) := by
  apply outside rem
  · exact ⟨1,17937+31104*j,by decide,by omega,by unfold r090_v; omega⟩
  · refine ⟨by unfold r090_v; omega,by unfold r090_v; omega,?_⟩
    unfold r090_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r090_v; omega

theorem r090_xa (j : Nat) : Path (X (r090_a j)) 2 (r090_M1 j) 0 0 "EE" := by
  have base : Path 17936 2 4484 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r090_a j) = 17936+31104*j by unfold X r090_a; omega,
      show r090_M1 j = 4484+7776*j by rfl]
  exact liftAffine (z:=7776) base (by decide) (by decide) j

theorem r090_xu (j : Nat) : Path (X (r090_u j)) 0 (r090_M1 j) 0 0 "" := by
  have base : Path 4484 0 4484 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r090_u j) = 4484+7776*j by unfold X r090_u; omega,
      show r090_M1 j = 4484+7776*j by rfl]
  exact liftAffine (z:=7776) base (by decide) (by decide) j

theorem r090_yu (j : Nat) : Path (Y (r090_u j)) 5 (r090_M2 j) 2 10 "EOOEE" := by
  have base : Path 40358 5 11351 2 10 "EOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (r090_u j) = 40358+69984*j by unfold Y r090_u; omega,
      show r090_M2 j = 11351+19683*j by rfl]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem r090_xv (j : Nat) : Path (X (r090_v j)) 8 (r090_M2 j) 3 170 "EOEOEEEO" := by
  have base : Path 107618 8 11351 3 170 "EOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r090_v j) = 107618+186624*j by unfold X r090_v; omega,
      show r090_M2 j = 11351+19683*j by rfl]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem r090_yv (j : Nat) : Path (Y (r090_v j)) 5 (r090_M3 j) 1 4 "EEOEE" := by
  have base : Path 968564 5 90803 1 4 "EEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (r090_v j) = 968564+1679616*j by unfold Y r090_v; omega,
      show r090_M3 j = 90803+157464*j by rfl]
  exact liftAffine (z:=52488) base (by decide) (by decide) j

theorem r090_ya (j : Nat) : Path (Y (r090_a j)) 4 (r090_M3 j) 2 14 "EOEO" := by
  have base : Path 161426 4 90803 2 14 "EOEO" := by
    unfold Path; decide +kernel
  rw [show Y (r090_a j) = 161426+279936*j by unfold Y r090_a; omega,
      show r090_M3 j = 90803+157464*j by rfl]
  exact liftAffine (z:=17496) base (by decide) (by decide) j

theorem r090_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r090_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r090_xa j).1] at h1
  have xu : Converges (X (r090_u j)) := (converges_shift _ 0).mp (by rwa [(r090_xu j).1])
  have h2 := (converges_shift _ 5).mpr (r090_u_ok rem j xu)
  rw [(r090_yu j).1] at h2
  have xv : Converges (X (r090_v j)) := (converges_shift _ 8).mp (by rwa [(r090_xv j).1])
  have h3 := (converges_shift _ 5).mpr (r090_v_ok rem j xv)
  rw [(r090_yv j).1] at h3
  exact (converges_shift _ 4).mp (by rwa [(r090_ya j).1])

/-! Residue 122 modulo 128; original a ≡ 65 (mod 81). -/
def r122_a (j : Nat) := 8570+10368*j
def r122_u (j : Nat) := 2856+3456*j
def r122_v (j : Nat) := 20803362+25165824*j
def r122_M1 (j : Nat) := 6428+7776*j
def r122_M2 (j : Nat) := 16271+19683*j
def r122_M3 (j : Nat) := 231410+279936*j

theorem r122_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r122_u j) := by
  apply outside rem
  · exact ⟨1,1429+1728*j,by decide,by omega,by unfold r122_u; omega⟩
  · refine ⟨by unfold r122_u; omega,by unfold r122_u; omega,?_⟩
    unfold r122_u
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r122_u; omega

theorem r122_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r122_v j) := by
  apply outside rem
  · exact ⟨2,5200841+6291456*j,by decide,by omega,by unfold r122_v; omega⟩
  · refine ⟨by unfold r122_v; omega,by unfold r122_v; omega,?_⟩
    unfold r122_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r122_v; omega

theorem r122_xa (j : Nat) : Path (X (r122_a j)) 2 (r122_M1 j) 0 0 "EE" := by
  have base : Path 25712 2 6428 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r122_a j) = 25712+31104*j by unfold X r122_a; omega,
      show r122_M1 j = 6428+7776*j by rfl]
  exact liftAffine (z:=7776) base (by decide) (by decide) j

theorem r122_xu (j : Nat) : Path (X (r122_u j)) 2 (r122_M1 j) 1 2 "EO" := by
  have base : Path 8570 2 6428 1 2 "EO" := by
    unfold Path; decide +kernel
  rw [show X (r122_u j) = 8570+10368*j by unfold X r122_u; omega,
      show r122_M1 j = 6428+7776*j by rfl]
  exact liftAffine (z:=2592) base (by decide) (by decide) j

theorem r122_yu (j : Nat) : Path (Y (r122_u j)) 7 (r122_M2 j) 3 124 "EEOOEEO" := by
  have base : Path 77132 7 16271 3 124 "EEOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r122_u j) = 77132+93312*j by unfold Y r122_u; omega,
      show r122_M2 j = 16271+19683*j by rfl]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem r122_xv (j : Nat) : Path (X (r122_v j)) 23 (r122_M2 j) 7 178312 "EEEOEEOEOEOOEOEEOEEEEEE" := by
  have base : Path 62410088 23 16271 7 178312 "EEEOEEOEOEOOEOEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show X (r122_v j) = 62410088+75497472*j by unfold X r122_v; omega,
      show r122_M2 j = 16271+19683*j by rfl]
  exact liftAffine (z:=9) base (by decide) (by decide) j

theorem r122_yv (j : Nat) : Path (Y (r122_v j)) 16 (r122_M3 j) 3 34322 "EOEEEEEEEOEEEEEO" := by
  have base : Path 561690794 16 231410 3 34322 "EOEEEEEEEOEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r122_v j) = 561690794+679477248*j by unfold Y r122_v; omega,
      show r122_M3 j = 231410+279936*j by rfl]
  exact liftAffine (z:=10368) base (by decide) (by decide) j

theorem r122_ya (j : Nat) : Path (Y (r122_a j)) 0 (r122_M3 j) 0 0 "" := by
  have base : Path 231410 0 231410 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r122_a j) = 231410+279936*j by unfold Y r122_a; omega,
      show r122_M3 j = 231410+279936*j by rfl]
  exact liftAffine (z:=279936) base (by decide) (by decide) j

theorem r122_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r122_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r122_xa j).1] at h1
  have xu : Converges (X (r122_u j)) := (converges_shift _ 2).mp (by rwa [(r122_xu j).1])
  have h2 := (converges_shift _ 7).mpr (r122_u_ok rem j xu)
  rw [(r122_yu j).1] at h2
  have xv : Converges (X (r122_v j)) := (converges_shift _ 23).mp (by rwa [(r122_xv j).1])
  have h3 := (converges_shift _ 16).mpr (r122_v_ok rem j xv)
  rw [(r122_yv j).1] at h3
  exact (converges_shift _ 0).mp (by rwa [(r122_ya j).1])

/-! Residue 74 modulo 256; original a ≡ 65 (mod 81). -/
def r074_a (j : Nat) := 4682+20736*j
def r074_u (j : Nat) := 5548+24576*j
def r074_v (j : Nat) := 12484+55296*j
def r074_M1 (j : Nat) := 3512+15552*j
def r074_M2 (j : Nat) := 37454+165888*j
def r074_M3 (j : Nat) := 4445+19683*j

theorem r074_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r074_u j) := by
  apply outside rem
  · exact ⟨1,2775+12288*j,by decide,by omega,by unfold r074_u; omega⟩
  · refine ⟨by unfold r074_u; omega,by unfold r074_u; omega,?_⟩
    unfold r074_u
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r074_u; omega

theorem r074_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r074_v j) := by
  apply outside rem
  · exact ⟨1,6243+27648*j,by decide,by omega,by unfold r074_v; omega⟩
  · refine ⟨by unfold r074_v; omega,by unfold r074_v; omega,?_⟩
    unfold r074_v
    rintro (⟨b,k,d,eq,book,phase⟩ | ⟨b,k,d,eq,book,phase⟩)
    · cases k with
      | zero =>
          simp at book phase
          omega
      | succ k =>
          have eight : 9*b+1 = 8*(4^k*d) := by
            calc
              9*b+1 = 2*4^(k+1)*d := book
              _ = 8*(4^k*d) := by
                rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
                ac_rfl
          clear book phase
          omega
    · omega
  · unfold r074_v; omega

theorem r074_xa (j : Nat) : Path (X (r074_a j)) 2 (r074_M1 j) 0 0 "EE" := by
  have base : Path 14048 2 3512 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r074_a j) = 14048+62208*j by unfold X r074_a; omega,
      show r074_M1 j = 3512+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r074_xu (j : Nat) : Path (X (r074_u j)) 7 (r074_M1 j) 3 94 "EOOEEEO" := by
  have base : Path 16646 7 3512 3 94 "EOOEEEO" := by
    unfold Path; decide +kernel
  rw [show X (r074_u j) = 16646+73728*j by unfold X r074_u; omega,
      show r074_M1 j = 3512+15552*j by rfl]
  exact liftAffine (z:=576) base (by decide) (by decide) j

theorem r074_yu (j : Nat) : Path (Y (r074_u j)) 2 (r074_M2 j) 0 0 "EE" := by
  have base : Path 149816 2 37454 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show Y (r074_u j) = 149816+663552*j by unfold Y r074_u; omega,
      show r074_M2 j = 37454+165888*j by rfl]
  exact liftAffine (z:=165888) base (by decide) (by decide) j

theorem r074_xv (j : Nat) : Path (X (r074_v j)) 0 (r074_M2 j) 0 0 "" := by
  have base : Path 37454 0 37454 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r074_v j) = 37454+165888*j by unfold X r074_v; omega,
      show r074_M2 j = 37454+165888*j by rfl]
  exact liftAffine (z:=165888) base (by decide) (by decide) j

theorem r074_yv (j : Nat) : Path (Y (r074_v j)) 11 (r074_M3 j) 3 1984 "EEEEEEOOEEO" := by
  have base : Path 337088 11 4445 3 1984 "EEEEEEOOEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r074_v j) = 337088+1492992*j by unfold Y r074_v; omega,
      show r074_M3 j = 4445+19683*j by rfl]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem r074_ya (j : Nat) : Path (Y (r074_a j)) 8 (r074_M3 j) 2 14 "EOEOEEEE" := by
  have base : Path 126434 8 4445 2 14 "EOEOEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (r074_a j) = 126434+559872*j by unfold Y r074_a; omega,
      show r074_M3 j = 4445+19683*j by rfl]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem r074_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r074_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r074_xa j).1] at h1
  have xu : Converges (X (r074_u j)) := (converges_shift _ 7).mp (by rwa [(r074_xu j).1])
  have h2 := (converges_shift _ 2).mpr (r074_u_ok rem j xu)
  rw [(r074_yu j).1] at h2
  have xv : Converges (X (r074_v j)) := (converges_shift _ 0).mp (by rwa [(r074_xv j).1])
  have h3 := (converges_shift _ 11).mpr (r074_v_ok rem j xv)
  rw [(r074_yv j).1] at h3
  exact (converges_shift _ 8).mp (by rwa [(r074_ya j).1])

/-! Residue 202 modulo 256; original a ≡ 65 (mod 81). -/
def r202_a (j : Nat) := 15050+20736*j
def r202_u (j : Nat) := 3762+5184*j
def r202_v (j : Nat) := 20067+27648*j
def r202_M1 (j : Nat) := 11288+15552*j
def r202_M2 (j : Nat) := 101594+139968*j
def r202_M3 (j : Nat) := 42860+59049*j

theorem r202_u_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r202_u j) := by
  apply outside rem
  · exact ⟨2,941+1296*j,by decide,by omega,by unfold r202_u; omega⟩
  · refine ⟨by unfold r202_u; omega,by unfold r202_u; omega,?_⟩
    unfold r202_u
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r202_u; omega

theorem r202_v_ok (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r202_v j) := by
  apply outside rem
  · exact ⟨0,20069+27648*j,by decide,by omega,by unfold r202_v; omega⟩
  · refine ⟨by unfold r202_v; omega,by unfold r202_v; omega,?_⟩
    unfold r202_v
    rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · unfold r202_v; omega

theorem r202_xa (j : Nat) : Path (X (r202_a j)) 2 (r202_M1 j) 0 0 "EE" := by
  have base : Path 45152 2 11288 0 0 "EE" := by
    unfold Path; decide +kernel
  rw [show X (r202_a j) = 45152+62208*j by unfold X r202_a; omega,
      show r202_M1 j = 11288+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r202_xu (j : Nat) : Path (X (r202_u j)) 0 (r202_M1 j) 0 0 "" := by
  have base : Path 11288 0 11288 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (r202_u j) = 11288+15552*j by unfold X r202_u; omega,
      show r202_M1 j = 11288+15552*j by rfl]
  exact liftAffine (z:=15552) base (by decide) (by decide) j

theorem r202_yu (j : Nat) : Path (Y (r202_u j)) 0 (r202_M2 j) 0 0 "" := by
  have base : Path 101594 0 101594 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (r202_u j) = 101594+139968*j by unfold Y r202_u; omega,
      show r202_M2 j = 101594+139968*j by rfl]
  exact liftAffine (z:=139968) base (by decide) (by decide) j

theorem r202_xv (j : Nat) : Path (X (r202_v j)) 4 (r202_M2 j) 3 23 "OOEO" := by
  have base : Path 60203 4 101594 3 23 "OOEO" := by
    unfold Path; decide +kernel
  rw [show X (r202_v j) = 60203+82944*j by unfold X r202_v; omega,
      show r202_M2 j = 101594+139968*j by rfl]
  exact liftAffine (z:=5184) base (by decide) (by decide) j

theorem r202_yv (j : Nat) : Path (Y (r202_v j)) 10 (r202_M3 j) 4 491 "OEEEOEOOEE" := by
  have base : Path 541829 10 42860 4 491 "OEEEOEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (r202_v j) = 541829+746496*j by unfold Y r202_v; omega,
      show r202_M3 j = 42860+59049*j by rfl]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem r202_ya (j : Nat) : Path (Y (r202_a j)) 8 (r202_M3 j) 3 170 "EOEOEEEO" := by
  have base : Path 406370 8 42860 3 170 "EOEOEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (r202_a j) = 406370+559872*j by unfold Y r202_a; omega,
      show r202_M3 j = 42860+59049*j by rfl]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem r202_transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) : Transfer (r202_a j) := by
  intro hx
  have h1 := (converges_shift _ 2).mpr hx
  rw [(r202_xa j).1] at h1
  have xu : Converges (X (r202_u j)) := (converges_shift _ 0).mp (by rwa [(r202_xu j).1])
  have h2 := (converges_shift _ 0).mpr (r202_u_ok rem j xu)
  rw [(r202_yu j).1] at h2
  have xv : Converges (X (r202_v j)) := (converges_shift _ 4).mp (by rwa [(r202_xv j).1])
  have h3 := (converges_shift _ 10).mpr (r202_v_ok rem j xv)
  rw [(r202_yv j).1] at h3
  exact (converges_shift _ 8).mp (by rwa [(r202_ya j).1])

theorem cover (a : Nat) (two : a%4=2) : a%64=2 ∨ a%64=6 ∨ a%64=14 ∨ a%64=18 ∨ a%64=22 ∨ a%64=30 ∨ a%64=34 ∨ a%64=38 ∨ a%64=42 ∨ a%64=46 ∨ a%64=50 ∨ a%64=54 ∨ a%64=62 ∨ a%128=10 ∨ a%128=26 ∨ a%128=58 ∨ a%128=90 ∨ a%128=122 ∨ a%256=74 ∨ a%256=202 := by
  have base : a%64=2 ∨ a%64=6 ∨ a%64=10 ∨ a%64=14 ∨ a%64=18 ∨ a%64=22 ∨ a%64=26 ∨ a%64=30 ∨ a%64=34 ∨ a%64=38 ∨ a%64=42 ∨ a%64=46 ∨ a%64=50 ∨ a%64=54 ∨ a%64=58 ∨ a%64=62 := by omega
  rcases base with b2 | b6 | b10 | b14 | b18 | b22 | b26 | b30 | b34 | b38 | b42 | b46 | b50 | b54 | b58 | b62
  · exact Or.inl b2
  · exact Or.inr (Or.inl b6)
  · have mid : a%128=10 ∨ a%128=74 := by omega
    rcases mid with hleft | hright
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hleft)))))))))))))
    · have last : a%256=74 ∨ a%256=202 := by omega
      rcases last with h74 | h202
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h74))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h202)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inl b14))
  · exact Or.inr (Or.inr (Or.inr (Or.inl b18)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b22))))
  · have mid : a%128=26 ∨ a%128=90 := by omega
    rcases mid with hleft | hright
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hleft))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hright))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b30)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b34))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b38)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b42))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b46)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b50))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b54)))))))))))
  · have mid : a%128=58 ∨ a%128=122 := by omega
    rcases mid with hleft | hright
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hleft)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hright)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b62))))))))))))

theorem transfer (rem : CollatzResidualBase0W768Complete.Remaining0) (a : Nat) (phase : a%81=65) (two : a%4=2) : Transfer a := by
  have cover := cover a two
  rcases cover with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19
  · have eq : a = r002_a (a/5184) := by unfold r002_a; omega
    rw [eq]
    exact r002_transfer rem (a/5184)
  · have eq : a = r006_a (a/5184) := by unfold r006_a; omega
    rw [eq]
    exact r006_transfer rem (a/5184)
  · have eq : a = r014_a (a/5184) := by unfold r014_a; omega
    rw [eq]
    exact r014_transfer rem (a/5184)
  · have eq : a = r018_a (a/5184) := by unfold r018_a; omega
    rw [eq]
    exact r018_transfer rem (a/5184)
  · have eq : a = r022_a (a/5184) := by unfold r022_a; omega
    rw [eq]
    exact r022_transfer rem (a/5184)
  · have eq : a = r030_a (a/5184) := by unfold r030_a; omega
    rw [eq]
    exact r030_transfer rem (a/5184)
  · have eq : a = r034_a (a/5184) := by unfold r034_a; omega
    rw [eq]
    exact r034_transfer rem (a/5184)
  · have eq : a = r038_a (a/5184) := by unfold r038_a; omega
    rw [eq]
    exact r038_transfer rem (a/5184)
  · have eq : a = r042_a (a/5184) := by unfold r042_a; omega
    rw [eq]
    exact r042_transfer rem (a/5184)
  · have eq : a = r046_a (a/5184) := by unfold r046_a; omega
    rw [eq]
    exact r046_transfer rem (a/5184)
  · have eq : a = r050_a (a/5184) := by unfold r050_a; omega
    rw [eq]
    exact r050_transfer rem (a/5184)
  · have eq : a = r054_a (a/5184) := by unfold r054_a; omega
    rw [eq]
    exact r054_transfer rem (a/5184)
  · have eq : a = r062_a (a/5184) := by unfold r062_a; omega
    rw [eq]
    exact r062_transfer rem (a/5184)
  · have eq : a = r010_a (a/10368) := by unfold r010_a; omega
    rw [eq]
    exact r010_transfer rem (a/10368)
  · have eq : a = r026_a (a/10368) := by unfold r026_a; omega
    rw [eq]
    exact r026_transfer rem (a/10368)
  · have eq : a = r058_a (a/10368) := by unfold r058_a; omega
    rw [eq]
    exact r058_transfer rem (a/10368)
  · have eq : a = r090_a (a/10368) := by unfold r090_a; omega
    rw [eq]
    exact r090_transfer rem (a/10368)
  · have eq : a = r122_a (a/10368) := by unfold r122_a; omega
    rw [eq]
    exact r122_transfer rem (a/10368)
  · have eq : a = r074_a (a/20736) := by unfold r074_a; omega
    rw [eq]
    exact r074_transfer rem (a/20736)
  · have eq : a = r202_a (a/20736) := by unfold r202_a; omega
    rw [eq]
    exact r202_transfer rem (a/20736)

end Base65SelectorTwo
