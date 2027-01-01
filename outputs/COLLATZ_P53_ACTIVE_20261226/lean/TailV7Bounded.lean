import TailGateExtend
import PortV7TerminalWideUnion
namespace TailV7Bounded
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge TerrasClock GapSkewFast103
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open TailMatureBounded (AllLive)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem give {j : Nat} (ih : Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j → Transfer j) (hf : FlexSafe j)
    (n : ∀ m r, (m,r) ∈ masks → j%m≠r) (retain : ¬R107Adaptive.Added135 j) : Transfer j := by
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := uOfFlex hf ng direct fav
  have live : P53Balance.Live j := by
    refine ⟨(P53Local521.liveSpec j).mpr ⟨hu.1,?_⟩,?_⟩
    · rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
      · exact PhaseSeven.avoidsParent hu (n 32 3 (by decide)) (n 2048 341 (by decide)) (n 2048 1075 (by decide)) old
      · exact n 2048 7 (by decide) seven
      · exact n 256 199 (by decide) e199
      · exact n 2048 13 (by decide) h13
      · exact n 2048 21 (by decide) h21
      · exact n 2048 25 (by decide) h25
      · rcases prev with h|h|h
        · exact n 2048 1 (by decide) h
        · exact n 2048 27 (by decide) h
        · exact n 2048 31 (by decide) h
      · rcases mid with h|h
        · exact n 2048 33 (by decide) h
        · exact n 2048 37 (by decide) h
      · rcases last with h|h
        · exact n 2048 39 (by decide) h
        · exact n 2048 677 (by decide) h
      · exact n 2048 29 (by decide) ph29
      · rcases both with h|h
        · exact n 2048 217 (by decide) h
        · exact n 2048 1557 (by decide) h
      · exact n 2048 43 (by decide) ph43
      · exact n 2048 49 (by decide) ph49
    · rintro (h|h|h)
      · exact n 2048 55 (by decide) h
      · exact n 2048 57 (by decide) h
      · exact n 2048 69 (by decide) h
  refine ih live retain
    (n 2048 51 (by decide)) (n 2048 1569 (by decide)) ?_
  rintro ((h|h|h|h)|h)
  · exact n 2048 2041 (by decide) h
  · exact n 2048 555 (by decide) h
  · exact n 2048 1239 (by decide) h
  · exact n 2048 405 (by decide) h
  · exact n 2048 829 (by decide) h




private theorem retain {b d : Nat} (t : Nat)
    (h : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) :
    ¬ R107Adaptive.Added135 (b+d*t) := by
  rintro ⟨z,eq⟩
  apply P53Three.affineAvoid (t:=t) h
  rw [eq,(R107Adaptive.rowSpec z).1,Nat.add_mod,Nat.mul_mod]
  rw [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by decide)

private theorem not85 {i : Nat} (h : i%2048≠85) : ¬Joint73_1107_85.Cut85 i := by
  rintro ⟨r, hr, u, rfl⟩
  have all : Joint73_1107_85.rows.all (fun r =>
      decide (r.a%2048=85 ∧ r.d%2048=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply h
  rw [Nat.add_mod,Nat.mul_mod,ha,hd]
  simp

private theorem not56 (b d t : Nat)
    (h : b%Nat.gcd d 49152 ≠ 1107%Nat.gcd d 49152) :
    ¬ Phase1107AdaptiveNet.Cut (b+d*t) := by
  rintro ⟨r, hr, u, eq, _⟩
  have all : Phase1107AdaptiveDirect.rows.all (fun r =>
    decide (r.a%49152=1107 ∧ r.d%49152=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all r hr)
  apply P53Three.affineAvoid (t:=t) h
  change b+d*t=r.a+r.d*u at eq
  have he : (r.a+r.d*u)%49152=1107 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hd]
    simp
  rw [eq]
  exact he

private theorem notNine (b d t : Nat)
    (h : b%Nat.gcd d 219122084616339456 ≠ 88448257512461395%Nat.gcd d 219122084616339456) :
    ¬ NineCRT.Cut (b+d*t) := by
  rintro ⟨v,_,_,eq⟩
  have eq' : b+d*t=88448257512461395+219122084616339456*v := by
    unfold NineCRT.origin NineCRT.idx at eq
    omega
  apply P53Three.affineAvoid (t:=t) h
  omega

private theorem localPay (b d t : Nat) (ext : LiveNow (b+d*t) → Transfer (b+d*t))
    (hf : AffineFlex b d)
    (hm : masks.all (fun p => decide (b%Nat.gcd d p.1 ≠ p.2%Nat.gcd d p.1))=true)
    (hr : b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d)
    (h73 : b%Nat.gcd d 2048 ≠ 73%Nat.gcd d 2048)
    (h85 : b%Nat.gcd d 2048 ≠ 85%Nat.gcd d 2048)
    (h56 : b%Nat.gcd d 49152 ≠ 1107%Nat.gcd d 49152)
    (hN : b%Nat.gcd d 219122084616339456 ≠ 88448257512461395%Nat.gcd d 219122084616339456)
    (h17 : ¬Phase1107GuardedCandidate.Cut (b+d*t)) : Transfer (b+d*t) := by
  apply give
  · intro l a p q c
    apply ext
    refine ⟨⟨⟨l,a,p,q,c⟩,?_,not56 b d t h56⟩, notNine b d t hN⟩
    rintro (e|e|e)
    · exact P53Three.affineAvoid (t:=t) h73 e
    · exact h17 e
    · have h' : (b+d*t)%2048≠85 := by
        intro he
        exact P53Three.affineAvoid (t:=t) h85 he
      exact not85 h' e
  · exact affineFlex b d t hf
  · intro m r mem
    exact P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hm (m,r) mem))
  · exact retain t hr







private theorem quad0 (t : Nat) (get : AllLive (PortV7QuadBlind2.a0 t)) : Transfer (PortV7QuadBlind2.a0 t) := by
  have u1 : Transfer (41653557572019+190210142896128*t) := by
    apply localPay 41653557572019 190210142896128 t
    · exact fun live => get _ live (PortV7QuadBlind2.rank0 t)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h
      have := Phase1107GuardedCandidate.cut_phase _ h
      omega
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨1248197324663805,5699868278390784⟩) 46
    (Phase85Unweighted.xp ⟨41653557572019,190210142896128⟩) 30 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨41653557572019,190210142896128⟩) 19
    (Phase85Unweighted.yp ⟨1248197324663805,5699868278390784⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (e0 hx))

private theorem quad1 (t : Nat) (get : AllLive (PortV7QuadBlind2.a1 t)) : Transfer (PortV7QuadBlind2.a1 t) := by
  have u1 : Transfer (374521307640243+380420285792256*t) := by
    apply localPay 374521307640243 380420285792256 t
    · exact fun live => get _ live (PortV7QuadBlind2.rank1 t)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h
      have := Phase1107GuardedCandidate.cut_phase _ h
      omega
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨11222966811847677,11399736556781568⟩) 47
    (Phase85Unweighted.xp ⟨374521307640243,380420285792256⟩) 31 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨374521307640243,380420285792256⟩) 19
    (Phase85Unweighted.yp ⟨11222966811847677,11399736556781568⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (e0 hx))

private theorem quad5 (t : Nat) (hg : PortV7J5Down273.Guard t) (get : AllLive (PortV7J5Down273.a0 t)) : Transfer (PortV7J5Down273.a0 t) := by
  have u1 : Transfer (279416236192179+380420285792256*t) := by
    apply localPay 279416236192179 380420285792256 t
    · exact fun live => get _ live (show NewDown (PortV7J5Down273.a0 t) (279416236192179+380420285792256*t) from AutoRank.sound weights522 ⟨8373032672652285,11399736556781568,279416236192179,380420285792256⟩ (by decide +kernel) t)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h
      have := Phase1107GuardedCandidate.cut_phase _ h
      omega
  obtain ⟨h,q,hz,cut⟩ := hg
  have entrance : Converges (X (PortV7J5Down273.a0 t)) → Converges (X (279416236192179+380420285792256*t)) := by
    intro hx
    have eA := Phase85Unweighted.meet_sound (Phase85Unweighted.xp ⟨8373032672652285,11399736556781568⟩) 46
      ⟨302451406214705,411782264189298⟩ 0 (by decide +kernel) t
    have eC := Phase85Unweighted.meet_sound (Phase85Unweighted.xp ⟨279416236192179,380420285792256⟩) 30
      ⟨907354218644117,1235346792567894⟩ 0 (by decide +kernel) t
    rw [Phase85Unweighted.xp_at] at eA eC
    change orbit (X (PortV7J5Down273.a0 t)) 46 = PortV7J5Down273.z t at eA
    change orbit (X (279416236192179+380420285792256*t)) 30 =
      907354218644117+1235346792567894*t at eC
    rw [show 907354218644117+1235346792567894*t=3*PortV7J5Down273.z t+2 by unfold PortV7J5Down273.z; omega] at eC
    have g := (converges_shift (X (PortV7J5Down273.a0 t)) 46).mpr hx
    rw [eA] at g
    have gp := (converges_shift (PortV7J5Down273.z t) (h+2)).mpr g
    rw [PortV7OddRunKernel.join h q (PortV7J5Down273.z t) hz cut] at gp
    have gC := (converges_shift (3*PortV7J5Down273.z t+2) (h+2)).mp gp
    rw [←eC] at gC
    exact (converges_shift (X (279416236192179+380420285792256*t)) 30).mp gC
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨279416236192179,380420285792256⟩) 19
    (Phase85Unweighted.yp ⟨8373032672652285,11399736556781568⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (entrance hx))

private theorem quad9 (t : Nat) (get : AllLive (PortV7J1OddBlind2.a0 t)) : Transfer (PortV7J1OddBlind2.a0 t) := by
  have u1 : Transfer (469626379088307+760840571584512*t) := by
    apply localPay 469626379088307 760840571584512 t
    · exact fun live => get _ live (show NewDown (PortV7J1OddBlind2.a0 t) (469626379088307+760840571584512*t) from AutoRank.sound weights522 ⟨14072900951043069,22799473113563136,469626379088307,760840571584512⟩ (by decide +kernel) t)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h
      have := Phase1107GuardedCandidate.cut_phase _ h
      omega
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨14072900951043069,22799473113563136⟩) 48
    (Phase85Unweighted.xp ⟨469626379088307,760840571584512⟩) 32 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨469626379088307,760840571584512⟩) 19
    (Phase85Unweighted.yp ⟨14072900951043069,22799473113563136⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (u1 (e0 hx))

private theorem term0 (t : Nat) (get : AllLive (PortV7TerminalBlind2.a0 t)) : Transfer (PortV7TerminalBlind2.a0 t) := by
  have aux : Transfer (326968771916211+12173449145352192*t) := by
    apply localPay 326968771916211 12173449145352192 t
    · exact fun live => get _ live (PortV7TerminalBlind2.rank0 t)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h
      have := Phase1107GuardedCandidate.cut_phase _ h
      omega
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨9797999742249981,364791569817010176⟩) 46
    (Phase85Unweighted.xp ⟨13108303305124,488038239039168⟩) 0 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have terminal := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨13108303305124,488038239039168⟩) 6
    (Phase85Unweighted.yp ⟨13108303305124,488038239039168⟩) 6 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.yp_at] at terminal
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨13108303305124,488038239039168⟩) 0
    (Phase85Unweighted.xp ⟨326968771916211,12173449145352192⟩) 30 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨326968771916211,12173449145352192⟩) 19
    (Phase85Unweighted.yp ⟨9797999742249981,364791569817010176⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (aux (e1 (terminal (e0 hx))))

private theorem term1 (t : Nat) (get : AllLive (PortV7TerminalBlind2.a1 t)) : Transfer (PortV7TerminalBlind2.a1 t) := by
  have aux : Transfer (9457055630930355+24346898290704384*t) := by
    apply localPay 9457055630930355 24346898290704384 t
    · exact fun live => get _ live (PortV7TerminalBlind2.rank1 t)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h
      have := Phase1107GuardedCandidate.cut_phase _ h
      omega
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨283391677105007613,729583139634020352⟩) 46
    (Phase85Unweighted.xp ⟨379136982584500,976076478078336⟩) 0 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have terminal := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨379136982584500,976076478078336⟩) 7
    (Phase85Unweighted.yp ⟨379136982584500,976076478078336⟩) 7 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.yp_at] at terminal
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨379136982584500,976076478078336⟩) 0
    (Phase85Unweighted.xp ⟨9457055630930355,24346898290704384⟩) 30 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨9457055630930355,24346898290704384⟩) 19
    (Phase85Unweighted.yp ⟨283391677105007613,729583139634020352⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (aux (e1 (terminal (e0 hx))))

private theorem term2 (t : Nat) (get : AllLive (PortV7TerminalBlind2.a2 t)) : Transfer (PortV7TerminalBlind2.a2 t) := by
  have aux : Transfer (118067047224619443+389550372651270144*t) := by
    apply localPay 118067047224619443 389550372651270144 t
    · exact fun live => get _ live (PortV7TerminalBlind2.rank2 t)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro h
      have := Phase1107GuardedCandidate.cut_phase _ h
      omega
  have e0 := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨3538016464066145277,11673330234144325632⟩) 46
    (Phase85Unweighted.xp ⟨4733353146512077,15617223649253376⟩) 0 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.xp_at] at e0
  have terminal := Phase85Unweighted.shift_meet (Phase85Unweighted.xp ⟨4733353146512077,15617223649253376⟩) 11
    (Phase85Unweighted.yp ⟨4733353146512077,15617223649253376⟩) 11 (by decide +kernel) t
  rw [Phase85Unweighted.xp_at,Phase85Unweighted.yp_at] at terminal
  have e1 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨4733353146512077,15617223649253376⟩) 0
    (Phase85Unweighted.xp ⟨118067047224619443,389550372651270144⟩) 30 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.xp_at] at e1
  have e2 := Phase85Unweighted.shift_meet (Phase85Unweighted.yp ⟨118067047224619443,389550372651270144⟩) 19
    (Phase85Unweighted.yp ⟨3538016464066145277,11673330234144325632⟩) 35 (by decide +kernel) t
  rw [Phase85Unweighted.yp_at,Phase85Unweighted.yp_at] at e2
  exact fun hx => e2 (aux (e1 (terminal (e0 hx))))

theorem terminal (i : Nat) (h : PortV7TerminalBlind2.Candidate i) (get : AllLive i) : Transfer i := by
  rcases h with q|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · rcases q with (((⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,hg,rfl⟩)|⟨t,rfl⟩)
    · exact quad0 t get
    · exact quad1 t get
    · exact quad5 t hg get
    · exact quad9 t get
  · exact term0 t get
  · exact term1 t get
  · exact term2 t get

open PortV7WideMainChecks
private theorem toPay (a d b s t : Nat) (get : AllLive (a+d*t))
    (check : leafOK a d b s=true) : Transfer (b+s*t) := by
  simp only [leafOK,baseOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at check
  obtain ⟨hf, hm, hr, hOut, h73, h85, h56, hN, hp, hPhase, hRank⟩ := check
  apply localPay b s t (fun live => get _ live (AutoRank.sound weights522 ⟨a,d,b,s⟩ hRank t)) hf hm hr h73 h85 h56 hN
  intro h
  exact (P53Three.affineAvoid (t:=t) hp) (Phase1107GuardedCandidate.cut_phase _ h)

theorem wide (r m t : Nat) (hm : (r,m)∈boxes) (get : AllLive (AA (r+m*t))) : Transfer (AA (r+m*t)) := by
  have hc := List.all_eq_true.mp tablePASS (r,m) hm
  simp only [rowOK,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨_,_,hF,hG,hC⟩ := hc
  have eq : AA (r+m*t)=AA r+(45598946227126272*m)*t := by unfold AA; simp only [Nat.mul_add,Nat.mul_assoc]; omega
  rw [eq] at get
  apply PortV7Veto205WideKernel.transferFamily (r+m*t)
  · simpa only [FF,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using toPay _ _ _ _ t get hF
  · simpa only [GG,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using toPay _ _ _ _ t get hG
  · simpa only [CC,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using toPay _ _ _ _ t get hC

theorem restore (i : Nat) (h : PortV7TerminalWideUnion.Candidate i) (get : AllLive i) : Transfer i := by
  rcases h with h|⟨r,m,t,hm,rfl⟩
  · exact terminal i h get
  · exact wide r m t hm get
#print axioms terminal
#print axioms wide
#print axioms restore
end TailV7Bounded
