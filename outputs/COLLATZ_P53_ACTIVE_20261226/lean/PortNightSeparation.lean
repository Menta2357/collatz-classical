import PortNightFinite
import PortNightLive
namespace PortNightSeparation
open CentralBridge
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def oldRows : List (Nat×Nat) := [(291845973418279,3206175906594816),
  (115297174683757,1266637395197952),
  (64854660759613,712483534798848),
  (691783048102515,7599824371187712),
  (518837286076983,5699868278390784),
  (129709321519245,1424967069597696),
  (614918264980075,6755399441055744),
  (345891524051289,3799912185593856),
  (461188698735007,5066549580791808),
  (541065761875,5944066965504),
  (3390510517714905,3799912185593856),
  (9120186669405,100192997081088),
  (13680280003849,150289495621632),
  (16213665190227,178120883699712),
  (19216195780411,211106232532992),
  (21618220253449,237494511599616),
  (21618220253437,237494511599616),
  (21618220252891,237494511599616),
  (24320497785117,267181325549568),
  (24320497785189,267181325549568),
  (32427330380455,356241767399424),
  (32427330379891,356241767399424),
  (38432391562267,422212465065984),
  (38432391560749,422212465065984),
  (43236440507287,474989023199232),
  (43236440506507,474989023199232),
  (43236440505993,474989023199232),
  (48640995570247,534362651099136),
  (48640995569821,534362651099136),
  (57648587342521,633318697598976),
  (57648587342011,633318697598976),
  (76864783122709,844424930131968),
  (82081680025555,901736973729792),
  (86472881014557,949978046398464),
  (97281991140523,1068725302198272),
  (115297174685229,1266637395197952),
  (115297174685029,1266637395197952),
  (115297174685001,1266637395197952),
  (115297174684065,1266637395197952),
  (115297174683181,1266637395197952),
  (129709321520697,1424967069597696),
  (129709321521013,1424967069597696),
  (145922986709079,1603087953297408),
  (153729566244955,1688849860263936),
  (153729566244793,1688849860263936),
  (153729566244769,1688849860263936),
  (164163360051111,1803473947459584),
  (230594349367441,2533274790395904),
  (291845973418165,3206175906594816),
  (328326720095443,3606947894919168),
  (345891524051157,3799912185593856),
  (345891524051067,3799912185593856),
  (437768960127243,4809263859892224),
  (437768960127133,4809263859892224),
  (778255929115099,8549802417586176),
  (922377397469575,10133099161583616),
  (35229,73728),
  (93945,589824),
  (26013,73728),
  (69369,589824),
  (72093,73728),
  (15645,73728),
  (144669,147456),
  (54267,147456),
  (44445,147456),
  (59805,221184),
  (159481,589824),
  (50589,221184),
  (134905,589824),
  (22941,221184),
  (61177,589824)]

def newRows : List (Nat×Nat) := [(97079583812135079,146081389744226304),(535713789864957,1424967069597696),(12647933881445373,45598946227126272),(15854109788040189,22799473113563136)]

def Has (rs : List (Nat×Nat)) (i : Nat) : Prop :=
  ∃ r ∈ rs, ∃ t, i=r.1+r.2*t

theorem old_in (i : Nat) (h : Net15.Removed i) : Has oldRows i := by
  rcases h with ((hm|hp)|hs)|hn
  · rcases hm with hH | h295 | h109 | h627 | h567 | h141 | h619 | h345 | h415 | h2009
    · obtain ⟨t,rfl⟩ := hH
      exact ⟨(541065761875,5944066965504),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h295
      exact ⟨(291845973418279,3206175906594816),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h109
      exact ⟨(115297174683757,1266637395197952),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h627
      exact ⟨(691783048102515,7599824371187712),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h567
      exact ⟨(518837286076983,5699868278390784),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h141
      exact ⟨(129709321519245,1424967069597696),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h619
      exact ⟨(614918264980075,6755399441055744),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h345
      exact ⟨(345891524051289,3799912185593856),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h415
      exact ⟨(461188698735007,5066549580791808),by decide,t,rfl⟩
    · obtain ⟨t,rfl⟩ := h2009
      exact ⟨(3390510517714905,3799912185593856),by decide,t,rfl⟩
  · obtain ⟨⟨p,t⟩,rfl⟩ := hp
    cases p with
    | p0 => exact ⟨(9120186669405,100192997081088),by decide,t,rfl⟩
    | p1 => exact ⟨(13680280003849,150289495621632),by decide,t,rfl⟩
    | p2 => exact ⟨(16213665190227,178120883699712),by decide,t,rfl⟩
    | p3 => exact ⟨(19216195780411,211106232532992),by decide,t,rfl⟩
    | p4 => exact ⟨(21618220253449,237494511599616),by decide,t,rfl⟩
    | p5 => exact ⟨(21618220253437,237494511599616),by decide,t,rfl⟩
    | p6 => exact ⟨(21618220252891,237494511599616),by decide,t,rfl⟩
    | p7 => exact ⟨(24320497785117,267181325549568),by decide,t,rfl⟩
    | p8 => exact ⟨(24320497785189,267181325549568),by decide,t,rfl⟩
    | p9 => exact ⟨(32427330380455,356241767399424),by decide,t,rfl⟩
    | p10 => exact ⟨(32427330379891,356241767399424),by decide,t,rfl⟩
    | p11 => exact ⟨(38432391562267,422212465065984),by decide,t,rfl⟩
    | p12 => exact ⟨(38432391560749,422212465065984),by decide,t,rfl⟩
    | p13 => exact ⟨(43236440507287,474989023199232),by decide,t,rfl⟩
    | p14 => exact ⟨(43236440506507,474989023199232),by decide,t,rfl⟩
    | p15 => exact ⟨(43236440505993,474989023199232),by decide,t,rfl⟩
    | p16 => exact ⟨(48640995570247,534362651099136),by decide,t,rfl⟩
    | p17 => exact ⟨(48640995569821,534362651099136),by decide,t,rfl⟩
    | p18 => exact ⟨(57648587342521,633318697598976),by decide,t,rfl⟩
    | p19 => exact ⟨(57648587342011,633318697598976),by decide,t,rfl⟩
    | p20 => exact ⟨(76864783122709,844424930131968),by decide,t,rfl⟩
    | p21 => exact ⟨(82081680025555,901736973729792),by decide,t,rfl⟩
    | p22 => exact ⟨(86472881014557,949978046398464),by decide,t,rfl⟩
    | p23 => exact ⟨(97281991140523,1068725302198272),by decide,t,rfl⟩
    | p24 => exact ⟨(115297174685229,1266637395197952),by decide,t,rfl⟩
    | p25 => exact ⟨(115297174685029,1266637395197952),by decide,t,rfl⟩
    | p26 => exact ⟨(115297174685001,1266637395197952),by decide,t,rfl⟩
    | p27 => exact ⟨(115297174684065,1266637395197952),by decide,t,rfl⟩
    | p28 => exact ⟨(115297174683181,1266637395197952),by decide,t,rfl⟩
    | p29 => exact ⟨(129709321520697,1424967069597696),by decide,t,rfl⟩
    | p30 => exact ⟨(129709321521013,1424967069597696),by decide,t,rfl⟩
    | p31 => exact ⟨(145922986709079,1603087953297408),by decide,t,rfl⟩
    | p32 => exact ⟨(153729566244955,1688849860263936),by decide,t,rfl⟩
    | p33 => exact ⟨(153729566244793,1688849860263936),by decide,t,rfl⟩
    | p34 => exact ⟨(153729566244769,1688849860263936),by decide,t,rfl⟩
    | p35 => exact ⟨(164163360051111,1803473947459584),by decide,t,rfl⟩
    | p36 => exact ⟨(230594349367441,2533274790395904),by decide,t,rfl⟩
    | p37 => exact ⟨(291845973418165,3206175906594816),by decide,t,rfl⟩
    | p38 => exact ⟨(328326720095443,3606947894919168),by decide,t,rfl⟩
    | p39 => exact ⟨(345891524051157,3799912185593856),by decide,t,rfl⟩
    | p40 => exact ⟨(345891524051067,3799912185593856),by decide,t,rfl⟩
    | p41 => exact ⟨(437768960127243,4809263859892224),by decide,t,rfl⟩
    | p42 => exact ⟨(437768960127133,4809263859892224),by decide,t,rfl⟩
    | p43 => exact ⟨(778255929115099,8549802417586176),by decide,t,rfl⟩
    | p44 => exact ⟨(922377397469575,10133099161583616),by decide,t,rfl⟩
  · obtain ⟨t,rfl⟩ := hs
    exact ⟨(64854660759613,712483534798848),by decide,t,rfl⟩
  · obtain ⟨⟨p,t⟩,rfl⟩ := hn
    cases p with
    | p0 => exact ⟨(35229,73728),by decide,t,rfl⟩
    | p1 => exact ⟨(93945,589824),by decide,t,rfl⟩
    | p2 => exact ⟨(26013,73728),by decide,t,rfl⟩
    | p3 => exact ⟨(69369,589824),by decide,t,rfl⟩
    | p4 => exact ⟨(72093,73728),by decide,t,rfl⟩
    | p5 => exact ⟨(15645,73728),by decide,t,rfl⟩
    | p6 => exact ⟨(144669,147456),by decide,t,rfl⟩
    | p7 => exact ⟨(54267,147456),by decide,t,rfl⟩
    | p8 => exact ⟨(44445,147456),by decide,t,rfl⟩
    | p9 => exact ⟨(59805,221184),by decide,t,rfl⟩
    | p10 => exact ⟨(159481,589824),by decide,t,rfl⟩
    | p11 => exact ⟨(50589,221184),by decide,t,rfl⟩
    | p12 => exact ⟨(134905,589824),by decide,t,rfl⟩
    | p13 => exact ⟨(22941,221184),by decide,t,rfl⟩
    | p14 => exact ⟨(61177,589824),by decide,t,rfl⟩

theorem new_in (i : Nat) (h : PortNightFinite.Candidate i) : Has newRows i := by
  rcases h with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨(97079583812135079,146081389744226304),by decide,t,rfl⟩
  · exact ⟨(535713789864957,1424967069597696),by decide,t,rfl⟩
  · exact ⟨(12647933881445373,45598946227126272),by decide,t,rfl⟩
  · exact ⟨(15854109788040189,22799473113563136),by decide,t,rfl⟩

theorem disjoint (rs : List (Nat×Nat)) (a d t : Nat)
    (h : rs.all (fun r => decide (a%Nat.gcd d r.2 ≠ r.1%Nat.gcd d r.2))=true) :
    ¬Has rs (a+d*t) := by
  rintro ⟨r, hr, u, eq⟩
  have hh := of_decide_eq_true (List.all_eq_true.mp h r hr)
  have hl : (a+d*t) % Nat.gcd d r.2 = a % Nat.gcd d r.2 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left d r.2)]
    simp
  have hr' : (r.1+r.2*u) % Nat.gcd d r.2 = r.1 % Nat.gcd d r.2 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right d r.2)]
    simp
  exact hh (hl.symm.trans ((congrArg (fun z : Nat => z%Nat.gcd d r.2) eq).trans hr'))

theorem leaf_separate (i : Nat) (h : PortNightFinite.Leaf i) :
    ¬Net15.Removed i ∧ ¬PortNightFinite.Candidate i := by
  cases h <;> exact ⟨fun h => disjoint oldRows _ _ _ (by decide +kernel) (old_in _ h),
    fun h => disjoint newRows _ _ _ (by decide +kernel) (new_in _ h)⟩

#print axioms leaf_separate
end PortNightSeparation
