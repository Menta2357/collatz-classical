import Net11
namespace Net11Down
set_option maxHeartbeats 150000000

theorem down0 (t : Nat) :
    P53Balance.NewDown (Net11.target .p0 t) (Net11.source .p0 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (10663+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (113749+196608*t)
  exact AutoRank.sound P53Balance.weights522 ⟨113749,196608,10663,18432⟩
    (by decide +kernel) t

theorem down1 (t : Nat) :
    P53Balance.NewDown (Net11.target .p1 t) (Net11.source .p1 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (1447+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (15445+196608*t)
  exact AutoRank.sound P53Balance.weights522 ⟨15445,196608,1447,18432⟩
    (by decide +kernel) t

theorem down2 (t : Nat) :
    P53Balance.NewDown (Net11.target .p2 t) (Net11.source .p2 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (16503+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (198045+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨198045,221184,16503,18432⟩
    (by decide +kernel) t

theorem down3 (t : Nat) :
    P53Balance.NewDown (Net11.target .p3 t) (Net11.source .p3 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (15639+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (187677+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨187677,221184,15639,18432⟩
    (by decide +kernel) t

theorem down4 (t : Nat) :
    P53Balance.NewDown (Net11.target .p4 t) (Net11.source .p4 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (14199+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (170397+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨170397,221184,14199,18432⟩
    (by decide +kernel) t

theorem down5 (t : Nat) :
    P53Balance.NewDown (Net11.target .p5 t) (Net11.source .p5 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (11127+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (133533+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨133533,221184,11127,18432⟩
    (by decide +kernel) t

theorem down6 (t : Nat) :
    P53Balance.NewDown (Net11.target .p6 t) (Net11.source .p6 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (3351+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (40221+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨40221,221184,3351,18432⟩
    (by decide +kernel) t

theorem down7 (t : Nat) :
    P53Balance.NewDown (Net11.target .p7 t) (Net11.source .p7 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (877+12288*t) <
    729*AutoRank.rank P53Balance.weights522 (15801+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨15801,221184,877,12288⟩
    (by decide +kernel) t

theorem down8 (t : Nat) :
    P53Balance.NewDown (Net11.target .p8 t) (Net11.source .p8 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (781+12288*t) <
    729*AutoRank.rank P53Balance.weights522 (14073+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨14073,221184,781,12288⟩
    (by decide +kernel) t

theorem down9 (t : Nat) :
    P53Balance.NewDown (Net11.target .p9 t) (Net11.source .p9 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (2899+49152*t) <
    729*AutoRank.rank P53Balance.weights522 (17403+294912*t)
  exact AutoRank.sound P53Balance.weights522 ⟨17403,294912,2899,49152⟩
    (by decide +kernel) t

theorem down10 (t : Nat) :
    P53Balance.NewDown (Net11.target .p10 t) (Net11.source .p10 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (2899+98304*t) <
    729*AutoRank.rank P53Balance.weights522 (52219+1769472*t)
  exact AutoRank.sound P53Balance.weights522 ⟨52219,1769472,2899,98304⟩
    (by decide +kernel) t

theorem allDown (k : Net11.Port × Nat) :
    P53Balance.NewDown (Net11.dst k) (Net11.src k) := by
  rcases k with ⟨p,t⟩
  cases p with
  | p0 => exact down0 t
  | p1 => exact down1 t
  | p2 => exact down2 t
  | p3 => exact down3 t
  | p4 => exact down4 t
  | p5 => exact down5 t
  | p6 => exact down6 t
  | p7 => exact down7 t
  | p8 => exact down8 t
  | p9 => exact down9 t
  | p10 => exact down10 t

#print axioms allDown
end Net11Down
