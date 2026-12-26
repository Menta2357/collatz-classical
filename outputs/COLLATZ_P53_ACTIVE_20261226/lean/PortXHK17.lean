import XHK17
namespace PortXHK17
def mt (s : Nat) := 77+81*s
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut Remaining0)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384


def Extra (i : Nat) := ∃ n, i=org (mt n) ∧ n%9≠5
def Candidate (i : Nat) := XHK17.Candidate i ∨ Extra i
theorem phase {i : Nat} (h : Extra i) : i%2048=167 := by
  obtain ⟨n,rfl,_⟩ := h
  unfold org InputK17.org
  omega
def Get (a : Nat) := ∀ j, LiveNow j → ¬ Candidate j → NewDown a j → Transfer j
theorem pay {a d w : Nat} {p : Prog}
    (ok : Var167.checkLeaf (999999,999999) p)
    (price : AutoRank.check weights522 ⟨a,d,p.a,p.d⟩ = true)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (get : Get (a+d*w)) : Transfer (p.at w) := by
  apply Var167.port ok
  rintro i live old rfl _
  apply get _ live
  · rintro ((((((c|j)|j|j)|e)|f)|g)|h)
    · rcases LTwoK17.splitAll c with a|b
      · exact old a
      · exact off.1 (LTwoK17.phaseAll b)
    · exact off.2 (LTwoK17.phaseJ j)
    · obtain ⟨v,e⟩ := j
      apply off.2
      unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
      omega
    · obtain ⟨v,_,e⟩ := j
      apply off.2
      unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
      omega
    · exact off.1 (JointK17.phase e)
    · exact off.1 (V16K17.phase f)
    · exact off.1 (XHK17.phase g)
    · exact off.1 (phase h)
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w



theorem payL (w : Nat) (ok : w%9≠5) (get : Get (234758636860958785448103+245360639516638407819264*w)) :
    Transfer ((⟨6777470423497860848481,7083549724304467820544⟩ : Prog).at w) := by
  dsimp [Prog.at]
  have cases9 : w=9*(w/9)+0 ∨ w=9*(w/9)+1 ∨ w=9*(w/9)+2 ∨ w=9*(w/9)+3 ∨ w=9*(w/9)+4 ∨ w=9*(w/9)+6 ∨ w=9*(w/9)+7 ∨ w=9*(w/9)+8 := by omega
  rcases cases9 with e|e|e|e|e|e|e|e
  · have eg : 234758636860958785448103+245360639516638407819264*w=234758636860958785448103+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨6777470423497860848481,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=234758636860958785448103) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=480119276377597193267367+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨13861020147802328669025,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=480119276377597193267367) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=725479915894235601086631+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨20944569872106796489569,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=725479915894235601086631) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=970840555410874008905895+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨28028119596411264310113,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=970840555410874008905895) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=1216201194927512416725159+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨35111669320715732130657,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=1216201194927512416725159) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=1706922473960789232363687+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨49278768769324667771745,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=1706922473960789232363687) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=1952283113477427640182951+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨56362318493629135592289,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=1952283113477427640182951) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=2197643752994066048002215+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨63445868217933603412833,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=2197643752994066048002215) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get

theorem route (w : Nat) (ok : w%9≠5) (get : Get (org (mt w))) :
    Transfer (org (mt w)) := by
  rw [show org (mt w)=234758636860958785448103+245360639516638407819264*w by unfold org InputK17.org mt; omega] at get ⊢
  have pL := payL w ok get
  have pN : Transfer ((⟨1694367605874465212113,1770887431076116955136⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pH : Transfer ((⟨14474929507997872730109,15128635983451046019072⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pB : Transfer ((⟨14872594443801021325267,15544259980364064227328⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pI : Transfer ((⟨41781993718661854148317,43668922413972021313536⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pJ : Transfer ((⟨652843651854091471059,682326912718312833024⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pP : Transfer ((⟨6610041975022676144565,6908559991272917434368⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have e0 := shift_meet (xp ⟨234758636860958785448103,245360639516638407819264⟩) 46 (xp ⟨6777470423497860848481,7083549724304467820544⟩) 71 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨6777470423497860848481,7083549724304467820544⟩) 71 (xp ⟨1694367605874465212113,1770887431076116955136⟩) 69 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨1694367605874465212113,1770887431076116955136⟩) 69 (xp ⟨14474929507997872730109,15128635983451046019072⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨14474929507997872730109,15128635983451046019072⟩) 61 (xp ⟨14872594443801021325267,15544259980364064227328⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨14872594443801021325267,15544259980364064227328⟩) 23 (xp ⟨41781993718661854148317,43668922413972021313536⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨41781993718661854148317,43668922413972021313536⟩) 34 (xp ⟨652843651854091471059,682326912718312833024⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨652843651854091471059,682326912718312833024⟩) 28 (xp ⟨6610041975022676144565,6908559991272917434368⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨6610041975022676144565,6908559991272917434368⟩) 25 (yp ⟨234758636860958785448103,245360639516638407819264⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e7
  exact fun hx => (e7 (pP (e6 (pJ (e5 (pI (e4 (pB (e3 (pH (e2 (pN (e1 (pL (e0 hx)))))))))))))))

theorem active_iff : Remaining0 ↔ Rest Candidate := by
  rw [XHK17.active_iff]
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨n,rfl,ok⟩ := h
      exact route n ok (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)
theorem mtOld (n : Nat) (no : ¬InputK17.Guard (mt n)) : ¬Cut (org (mt n)) := by
  intro hh
  have h := (prior _).mp hh
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org LTwoK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold mt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org PrefixK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    have bad := (PrefixK17.domain_iff w).mp b.1
    unfold mt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org PortK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold mt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org FreeK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold mt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org SwitchK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwitchK17.Domain at b
    unfold mt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org XC17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold XC17.Domain at b
    unfold mt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org LeftK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold LeftK17.Domain at b
    unfold mt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org SwapK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwapK17.Domain at b
    unfold mt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org ForwardK17.org at e; omega
    subst t
    rcases g.2 with ⟨w,d⟩|⟨w,d⟩ <;> unfold mt at d <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org  at e; omega
    subst t
    exact no g
  exact oldHeight (mt n) h



theorem outside (n : Nat) :
    ¬XHK17.Candidate (org (mt n)) ↔ ¬InputK17.Guard (mt n) ∧ n%108≠10 := by
  constructor
  · intro h
    refine ⟨fun g => h (.inl (.inl (.inl (ofInput g)))),fun e => h (.inr ⟨n/108,?_⟩)⟩
    exact congrArg org (by unfold mt XHK17.ht; omega)
  · rintro ⟨no,nz⟩ (((old|⟨_,e,s,rfl⟩|⟨_,e,s,rfl⟩)|⟨u,e⟩)|⟨u,e⟩)
    · exact mtOld n no old
    · unfold org InputK17.org mt LNewK17.org at e
      omega
    · unfold org InputK17.org mt LPortK17.org at e
      omega
    · unfold org InputK17.org mt vt at e
      omega
    · unfold org InputK17.org mt XHK17.ht at e
      omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬XHK17.Candidate i ∧ Candidate i) ↔
    ∃ n, i=org (mt n) ∧ ¬InputK17.Guard (mt n) ∧ n%108≠10 ∧ n%9≠5 := by
  constructor
  · rintro ⟨_,out,old|⟨n,rfl,g⟩⟩
    · exact (out old).elim
    · exact ⟨n,rfl,((outside n).mp out).1,((outside n).mp out).2,g⟩
  · rintro ⟨n,rfl,no,nz,g⟩
    exact ⟨LPortK17.fresh _,(outside n).mpr ⟨no,nz⟩,.inr ⟨n,rfl,g⟩⟩
theorem remaining (n : Nat) :
    ¬Candidate (org (mt n)) ↔ ¬InputK17.Guard (mt n) ∧ n%9=5 := by
  constructor
  · intro out
    exact ⟨((outside n).mp (fun h => out (.inl h))).1,Classical.byContradiction fun g => out (.inr ⟨n,rfl,g⟩)⟩
  · rintro ⟨no,h⟩ (old|⟨u,e,g⟩)
    · exact (outside n).mpr ⟨no,by omega⟩ old
    · unfold org InputK17.org mt at e
      omega
theorem holdout (s : Nat) :
    LiveNow (org (mt (14+108*s))) ∧ ¬Candidate (org (mt (14+108*s))) := by
  refine ⟨LPortK17.fresh _,(remaining _).mpr ⟨?_,by omega⟩⟩
  rintro ⟨h,m,e,hg⟩
  dsimp [InputK17.mid,Prog.at,mt] at e
  cases h with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at e hg; omega
  | succ k => rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 m] at e; omega
end PortXHK17
