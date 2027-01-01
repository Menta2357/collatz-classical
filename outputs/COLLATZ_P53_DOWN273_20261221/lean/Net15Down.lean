import Net15
namespace Net15Down
set_option maxHeartbeats 150000000

theorem down0 (t : Nat) :
    P53Balance.NewDown (Net15.target .p0 t) (Net15.source .p0 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (2935+6144*t) <
    729*AutoRank.rank P53Balance.weights522 (35229+73728*t)
  exact AutoRank.sound P53Balance.weights522 ⟨35229,73728,2935,6144⟩
    (by decide +kernel) t

theorem down1 (t : Nat) :
    P53Balance.NewDown (Net15.target .p1 t) (Net15.source .p1 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (2935+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (93945+589824*t)
  exact AutoRank.sound P53Balance.weights522 ⟨93945,589824,2935,18432⟩
    (by decide +kernel) t

theorem down2 (t : Nat) :
    P53Balance.NewDown (Net15.target .p2 t) (Net15.source .p2 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (2167+6144*t) <
    729*AutoRank.rank P53Balance.weights522 (26013+73728*t)
  exact AutoRank.sound P53Balance.weights522 ⟨26013,73728,2167,6144⟩
    (by decide +kernel) t

theorem down3 (t : Nat) :
    P53Balance.NewDown (Net15.target .p3 t) (Net15.source .p3 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (2167+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (69369+589824*t)
  exact AutoRank.sound P53Balance.weights522 ⟨69369,589824,2167,18432⟩
    (by decide +kernel) t

theorem down4 (t : Nat) :
    P53Balance.NewDown (Net15.target .p4 t) (Net15.source .p4 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (6007+6144*t) <
    729*AutoRank.rank P53Balance.weights522 (72093+73728*t)
  exact AutoRank.sound P53Balance.weights522 ⟨72093,73728,6007,6144⟩
    (by decide +kernel) t

theorem down5 (t : Nat) :
    P53Balance.NewDown (Net15.target .p5 t) (Net15.source .p5 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (1303+6144*t) <
    729*AutoRank.rank P53Balance.weights522 (15645+73728*t)
  exact AutoRank.sound P53Balance.weights522 ⟨15645,73728,1303,6144⟩
    (by decide +kernel) t

theorem down6 (t : Nat) :
    P53Balance.NewDown (Net15.target .p6 t) (Net15.source .p6 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (12055+12288*t) <
    729*AutoRank.rank P53Balance.weights522 (144669+147456*t)
  exact AutoRank.sound P53Balance.weights522 ⟨144669,147456,12055,12288⟩
    (by decide +kernel) t

theorem down7 (t : Nat) :
    P53Balance.NewDown (Net15.target .p7 t) (Net15.source .p7 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (9043+24576*t) <
    729*AutoRank.rank P53Balance.weights522 (54267+147456*t)
  exact AutoRank.sound P53Balance.weights522 ⟨54267,147456,9043,24576⟩
    (by decide +kernel) t

theorem down8 (t : Nat) :
    P53Balance.NewDown (Net15.target .p8 t) (Net15.source .p8 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (3703+12288*t) <
    729*AutoRank.rank P53Balance.weights522 (44445+147456*t)
  exact AutoRank.sound P53Balance.weights522 ⟨44445,147456,3703,12288⟩
    (by decide +kernel) t

theorem down9 (t : Nat) :
    P53Balance.NewDown (Net15.target .p9 t) (Net15.source .p9 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (4983+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (59805+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨59805,221184,4983,18432⟩
    (by decide +kernel) t

theorem down10 (t : Nat) :
    P53Balance.NewDown (Net15.target .p10 t) (Net15.source .p10 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (4983+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (159481+589824*t)
  exact AutoRank.sound P53Balance.weights522 ⟨159481,589824,4983,18432⟩
    (by decide +kernel) t

theorem down11 (t : Nat) :
    P53Balance.NewDown (Net15.target .p11 t) (Net15.source .p11 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (4215+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (50589+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨50589,221184,4215,18432⟩
    (by decide +kernel) t

theorem down12 (t : Nat) :
    P53Balance.NewDown (Net15.target .p12 t) (Net15.source .p12 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (4215+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (134905+589824*t)
  exact AutoRank.sound P53Balance.weights522 ⟨134905,589824,4215,18432⟩
    (by decide +kernel) t

theorem down13 (t : Nat) :
    P53Balance.NewDown (Net15.target .p13 t) (Net15.source .p13 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (1911+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (22941+221184*t)
  exact AutoRank.sound P53Balance.weights522 ⟨22941,221184,1911,18432⟩
    (by decide +kernel) t

theorem down14 (t : Nat) :
    P53Balance.NewDown (Net15.target .p14 t) (Net15.source .p14 t) := by
  change 4096*AutoRank.rank P53Balance.weights522 (1911+18432*t) <
    729*AutoRank.rank P53Balance.weights522 (61177+589824*t)
  exact AutoRank.sound P53Balance.weights522 ⟨61177,589824,1911,18432⟩
    (by decide +kernel) t

theorem allDown (k : Net15.Port × Nat) :
    P53Balance.NewDown (Net15.dst k) (Net15.src k) := by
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
  | p11 => exact down11 t
  | p12 => exact down12 t
  | p13 => exact down13 t
  | p14 => exact down14 t

#print axioms allDown
end Net15Down
