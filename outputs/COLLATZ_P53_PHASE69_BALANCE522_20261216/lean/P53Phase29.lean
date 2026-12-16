import P53Rank29

namespace P53Local29
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Local345 (Meet move)
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Target (i : Nat) := i%2048=29
def Live (i : Nat) := P53Weighted.Need i ∧ ¬(Prior i ∨ Added i)
def Exterior : Prop := ∀ j, Live j → ¬Target j → Transfer j
def IH (a : Nat) : Prop :=
  ∀ j, Live j → ¬Target j → 4096 * rank j < 729 * rank a → Transfer j
def Use (a j : Nat) : Prop :=
  AutoRank.Edge rows j a ∧ ¬Target j ∧ (P53Repair677.Allowed j ∨ Transfer j)

theorem pay {a j : Nat} (ih : IH a) (ok : Use a j) : Transfer j := by
  obtain ⟨edge,no29,⟨allowed,n39,n677⟩|done⟩ := ok
  · obtain ⟨need,cut,_⟩ := P53Local345.admissible allowed
    have old : ¬Prior j := fun h => h.elim cut (fun q => q.elim allowed.2.1 allowed.2.2)
    exact ih j ⟨need,fun h => h.elim old (fun q => q.elim n39 n677)⟩
      no29 (contraction edge)
  · exact done

/-- Each constructor keeps a and the clock limit fixed. Only the current
    left endpoint changes. The final right endpoint is the original Y. -/
inductive Route (a lim : Nat) : Nat → Nat → Prop where
  | finish {x} (last : Meet lim x (Y a)) : Route a lim x 0
  | step {x j n} (cross : Meet lim x (X j)) (ok : Use a j)
      (rest : Route a lim (Y j) n) : Route a lim x (n+1)

theorem runRoute {a lim x n : Nat} (ih : IH a) (route : Route a lim x n) :
    Converges x → Converges (Y a) := by
  induction route with
  | finish last => exact (move last).mp
  | step cross ok _ recur => exact fun hx => recur (pay ih ok ((move cross).mp hx))


theorem source (a p t b d : Nat) (ok : P53N17.Allowed b d)
    (n1075 : b%Nat.gcd d 2048 ≠ 1075%Nat.gcd d 2048)
    (n199 : b%Nat.gcd d 256 ≠ 199%Nat.gcd d 256)
    (n7 : b%Nat.gcd d 2048 ≠ 7%Nat.gcd d 2048)
    (n941 : b%Nat.gcd d 2048 ≠ 941%Nat.gcd d 2048)
    (n283 : b%Nat.gcd d 2048 ≠ 283%Nat.gcd d 2048)
    (n13 : b%Nat.gcd d 2048 ≠ 13%Nat.gcd d 2048)
    (n21 : b%Nat.gcd d 2048 ≠ 21%Nat.gcd d 2048)
    (n25 : b%Nat.gcd d 2048 ≠ 25%Nat.gcd d 2048)
    (n1 : b%Nat.gcd d 2048 ≠ 1%Nat.gcd d 2048)
    (n27 : b%Nat.gcd d 2048 ≠ 27%Nat.gcd d 2048)
    (n31 : b%Nat.gcd d 2048 ≠ 31%Nat.gcd d 2048)
    (n33 : b%Nat.gcd d 2048 ≠ 33%Nat.gcd d 2048)
    (n37 : b%Nat.gcd d 2048 ≠ 37%Nat.gcd d 2048)
    (n39 : b%Nat.gcd d 2048 ≠ 39%Nat.gcd d 2048)
    (n677 : b%Nat.gcd d 2048 ≠ 677%Nat.gcd d 2048)
    (n29 : b%Nat.gcd d 2048 ≠ 29%Nat.gcd d 2048)
    (mem : (⟨a,p,b,d⟩ : Four.Row) ∈ extra) :
    Use (a+p*t) (b+d*t) := by
  refine ⟨edgeNew _ mem t,P53Three.affineAvoid n29,?_⟩
  rcases ok with ⟨safe,n3,n341⟩
  let j := b+d*t
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact Or.inr (P53Flex.neighborTransfer ng)
  by_cases direct : Base0Direct27.Direct j
  · exact Or.inr (Base0Direct27.transfer _ direct)
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact Or.inr (CollatzResidualBase0Rank0A11Favorable.transferRemoved fav)
  have hu := P53Flex.uOfFlex (P53Flex.affineFlex b d t safe) ng direct fav
  have off : PhaseSeven.Off j :=
    ⟨P53Three.affineAvoid n3,P53Three.affineAvoid n341,P53Three.affineAvoid n1075,
     P53Three.affineAvoid n199,P53Three.affineAvoid n7⟩
  have old : P53Phase25.Allowed j :=
    ⟨⟨⟨hu,off,P53Three.affineAvoid n941,P53Three.affineAvoid n283⟩,
      P53Three.affineAvoid n13⟩,P53Three.affineAvoid n21,P53Three.affineAvoid n25⟩
  have un : ¬P53Local322.Target j :=
    fun h => h.elim (P53Three.affineAvoid n1)
      (fun r => r.elim (P53Three.affineAvoid n27) (P53Three.affineAvoid n31))
  exact Or.inl ⟨⟨⟨old,un⟩,P53Three.affineAvoid n33,P53Three.affineAvoid n37⟩,
    P53Three.affineAvoid n39,P53Three.affineAvoid n677⟩

private theorem join {lim x y z k l o p b e : Nat} {w v : String}
    (lft : Path x k z o b w) (rgt : Path y l z p e v)
    (kl : k≤lim) (ll : l≤lim) : Meet lim x y :=
  ⟨k,l,z,o,p,b,e,w,v,kl,ll,lft,rgt⟩


theorem path0_0 (t : Nat) :
    Path (X (2077+6144*t)) 3 (7013+20736*t) 2 7 "OEO" := by
  have base : Path 6233 3 7013 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (2077+6144*t)=6233+18432*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path0_1 (t : Nat) :
    Path (X (265969+786432*t)) 10 (7013+20736*t) 2 131 "OEEEEEEOEE" := by
  have base : Path 797909 10 7013 2 131 "OEEEEEEOEE" := by
    unfold Path; decide +kernel
  rw [show X (265969+786432*t)=797909+2359296*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path0_2 (t : Nat) :
    Path (Y (265969+786432*t)) 9 (30674315+90699264*t) 7 2059 "OOOOOOOEE" := by
  have base : Path 7181183 9 30674315 7 2059 "OOOOOOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (265969+786432*t)=7181183+21233664*t by unfold Y; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path0_3 (t : Nat) :
    Path (X (1196863+3538944*t)) 8 (30674315+90699264*t) 7 2123 "OOOOOOEO" := by
  have base : Path 3590591 8 30674315 7 2123 "OOOOOOEO" := by
    unfold Path; decide +kernel
  rw [show X (1196863+3538944*t)=3590591+10616832*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path0_4 (t : Nat) :
    Path (Y (1196863+3538944*t)) 0 (32315321+95551488*t) 0 0 "" := by
  have base : Path 32315321 0 32315321 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (1196863+3538944*t)=32315321+95551488*t by unfold Y; omega]
  exact liftAffine (z:=95551488) base (by decide) (by decide) t

theorem path0_5 (t : Nat) :
    Path (X (19149819+56623104*t)) 4 (32315321+95551488*t) 2 5 "OOEE" := by
  have base : Path 57449459 4 32315321 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (19149819+56623104*t)=57449459+169869312*t by unfold X; omega]
  exact liftAffine (z:=10616832) base (by decide) (by decide) t

theorem path0_6 (t : Nat) :
    Path (Y (19149819+56623104*t)) 12 (3408257+10077696*t) 3 2081 "OEEOEEEEEEEO" := by
  have base : Path 517045133 12 3408257 3 2081 "OEEOEEEEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (19149819+56623104*t)=517045133+1528823808*t by unfold Y; omega]
  exact liftAffine (z:=373248) base (by decide) (by decide) t

theorem path0_7 (t : Nat) :
    Path (X (598431+1769472*t)) 7 (3408257+10077696*t) 5 211 "OOOOOEE" := by
  have base : Path 1795295 7 3408257 5 211 "OOOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (598431+1769472*t)=1795295+5308416*t by unfold X; omega]
  exact liftAffine (z:=41472) base (by decide) (by decide) t

theorem path0_8 (t : Nat) :
    Path (Y (598431+1769472*t)) 12 (106508+314928*t) 3 29 "OEOOEEEEEEEE" := by
  have base : Path 16157657 12 106508 3 29 "OEOOEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (598431+1769472*t)=16157657+47775744*t by unfold Y; omega]
  exact liftAffine (z:=11664) base (by decide) (by decide) t

theorem path0_9 (t : Nat) :
    Path (X (149605+442368*t)) 10 (106508+314928*t) 5 1661 "OEOEEEOOEO" := by
  have base : Path 448817 10 106508 5 1661 "OEOEEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (149605+442368*t)=448817+1327104*t by unfold X; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem path0_10 (t : Nat) :
    Path (Y (149605+442368*t)) 7 (2556155+7558272*t) 4 85 "OOEOOEE" := by
  have base : Path 4039355 7 2556155 4 85 "OOEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (149605+442368*t)=4039355+11943936*t by unfold Y; omega]
  exact liftAffine (z:=93312) base (by decide) (by decide) t

theorem path0_11 (t : Nat) :
    Path (X (852051+2519424*t)) 0 (2556155+7558272*t) 0 0 "" := by
  have base : Path 2556155 0 2556155 0 0 "" := by
    unfold Path; decide +kernel
  rw [show X (852051+2519424*t)=2556155+7558272*t by unfold X; omega]
  exact liftAffine (z:=7558272) base (by decide) (by decide) t

theorem path0_12 (t : Nat) :
    Path (Y (852051+2519424*t)) 7 (539189+1594323*t) 1 1 "OEEEEEE" := by
  have base : Path 23005397 7 539189 1 1 "OEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (852051+2519424*t)=23005397+68024448*t by unfold Y; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) t

theorem path0_13 (t : Nat) :
    Path (X (224407+663552*t)) 13 (539189+1594323*t) 8 20185 "OOOEOEOEOEEOO" := by
  have base : Path 673223 13 539189 8 20185 "OOOEOEOEOEEOO" := by
    unfold Path; decide +kernel
  rw [show X (224407+663552*t)=673223+1990656*t by unfold X; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path0_14 (t : Nat) :
    Path (Y (224407+663552*t)) 0 (6059009+17915904*t) 0 0 "" := by
  have base : Path 6059009 0 6059009 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (224407+663552*t)=6059009+17915904*t by unfold Y; omega]
  exact liftAffine (z:=17915904) base (by decide) (by decide) t

theorem path0_15 (t : Nat) :
    Path (X (12766305+37748736*t)) 9 (6059009+17915904*t) 4 331 "OEEEOOOEE" := by
  have base : Path 38298917 9 6059009 4 331 "OEEEOOOEE" := by
    unfold Path; decide +kernel
  rw [show X (12766305+37748736*t)=38298917+113246208*t by unfold X; omega]
  exact liftAffine (z:=221184) base (by decide) (by decide) t

theorem path0_16 (t : Nat) :
    Path (Y (12766305+37748736*t)) 18 (25880960+76527504*t) 9 89075 "OOOOEEOEEOOEOEEOEE" := by
  have base : Path 344690255 18 25880960 9 89075 "OOOOEEOEEOOEOEEOEE" := by
    unfold Path; decide +kernel
  rw [show Y (12766305+37748736*t)=344690255+1019215872*t by unfold Y; omega]
  exact liftAffine (z:=3888) base (by decide) (by decide) t

theorem path0_17 (t : Nat) :
    Path (X (34043479+100663296*t)) 21 (25880960+76527504*t) 12 4393321 "OOOEOEEOOEOEOEOEOEOEO" := by
  have base : Path 102130439 21 25880960 12 4393321 "OOOEOEEOOEOEOEOEOEOEO" := by
    unfold Path; decide +kernel
  rw [show X (34043479+100663296*t)=102130439+301989888*t by unfold X; omega]
  exact liftAffine (z:=144) base (by decide) (by decide) t

theorem path0_18 (t : Nat) :
    Path (Y (34043479+100663296*t)) 21 (11834+34992*t) 3 37 "OEOEOEEEEEEEEEEEEEEEE" := by
  have base : Path 919173953 21 11834 3 37 "OEOEOEEEEEEEEEEEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (34043479+100663296*t)=919173953+2717908992*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem path0_19 (t : Nat) :
    Path (Y (2077+6144*t)) 7 (11834+34992*t) 3 79 "OOEEEEO" := by
  have base : Path 56099 7 11834 3 79 "OOEEEEO" := by
    unfold Path; decide +kernel
  rw [show Y (2077+6144*t)=56099+165888*t by unfold Y; omega]
  exact liftAffine (z:=1296) base (by decide) (by decide) t

theorem route2077 (t : Nat) : Route (2077+6144*t) 21 (X (2077+6144*t)) 9 := by
  refine Route.step (join (path0_0 t) (path0_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 265969 786432
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=0) rfl)
  refine Route.step (join (path0_2 t) (path0_3 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 1196863 3538944
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=1) rfl)
  refine Route.step (join (path0_4 t) (path0_5 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 19149819 56623104
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=2) rfl)
  refine Route.step (join (path0_6 t) (path0_7 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 598431 1769472
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=3) rfl)
  refine Route.step (join (path0_8 t) (path0_9 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 149605 442368
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=4) rfl)
  refine Route.step (join (path0_10 t) (path0_11 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 852051 2519424
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=5) rfl)
  refine Route.step (join (path0_12 t) (path0_13 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 224407 663552
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=6) rfl)
  refine Route.step (join (path0_14 t) (path0_15 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 12766305 37748736
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=7) rfl)
  refine Route.step (join (path0_16 t) (path0_17 t) (by decide) (by decide)) ?_ ?_
  · exact source 2077 6144 t 34043479 100663296
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=8) rfl)
  exact Route.finish (join (path0_18 t) (path0_19 t) (by decide) (by decide))

theorem path1_0 (t : Nat) :
    Path (X (4125+6144*t)) 3 (13925+20736*t) 2 7 "OEO" := by
  have base : Path 12377 3 13925 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (4125+6144*t)=12377+18432*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path1_1 (t : Nat) :
    Path (X (8251+12288*t)) 4 (13925+20736*t) 2 5 "OOEE" := by
  have base : Path 24755 4 13925 2 5 "OOEE" := by
    unfold Path; decide +kernel
  rw [show X (8251+12288*t)=24755+36864*t by unfold X; omega]
  exact liftAffine (z:=2304) base (by decide) (by decide) t

theorem path1_2 (t : Nat) :
    Path (Y (8251+12288*t)) 10 (17624+26244*t) 4 419 "OEEOEEOOEE" := by
  have base : Path 222797 10 17624 4 419 "OEEOEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (8251+12288*t)=222797+331776*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path1_3 (t : Nat) :
    Path (Y (4125+6144*t)) 9 (17624+26244*t) 4 493 "OOEEEEOEO" := by
  have base : Path 111395 9 17624 4 493 "OOEEEEOEO" := by
    unfold Path; decide +kernel
  rw [show Y (4125+6144*t)=111395+165888*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem route4125 (t : Nat) : Route (4125+6144*t) 10 (X (4125+6144*t)) 1 := by
  refine Route.step (join (path1_0 t) (path1_1 t) (by decide) (by decide)) ?_ ?_
  · exact source 4125 6144 t 8251 12288
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=9) rfl)
  exact Route.finish (join (path1_2 t) (path1_3 t) (by decide) (by decide))

theorem liveSplit {i : Nat} (h : Target i) (hn : P53Weighted.Need i) :
    (∃ t, i=2077+6144*t) ∨ (∃ t, i=4125+6144*t) := by
  have ht := P53Local322.needTernary hn
  unfold Target at h
  by_cases z : i%6144=2077
  · exact Or.inl ⟨i/6144, by omega⟩
  · exact Or.inr ⟨i/6144, by omega⟩

theorem phase29 (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : IH i) : Transfer i := by
  rcases liveSplit p need with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact runRoute ih (route2077 t)
  · exact runRoute ih (route4125 t)

theorem strictCalls (i : Nat) (p : Target i) (need : P53Weighted.Need i)
    (ih : ∀ j, Live j → ¬Target j → rank j < rank i → Transfer j) : Transfer i :=
  phase29 i p need (fun j live off down => ih j live off (by omega))

theorem fromExterior (ext : Exterior) (i : Nat) (p : Target i)
    (need : P53Weighted.Need i) : Transfer i :=
  phase29 i p need (fun j live off _ => ext j live off)

theorem freshOfSafe {i : Nat} (p : i%2048=29) (hs : P53Three.Safe i) :
    Live i ∧ Target i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at p <;> omega
  have off : PhaseSeven.Off i := by unfold PhaseSeven.Off; omega
  have ok : P53Local345.Allowed i :=
    ⟨⟨⟨⟨⟨hu,off,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,
      by unfold P53Local322.Target; omega⟩,by omega,by omega⟩
  obtain ⟨need,cut,_⟩ := P53Local345.admissible ok
  have old : ¬Prior i := fun h => h.elim cut (fun q => q.elim ok.2.1 ok.2.2)
  exact ⟨⟨need,fun h => h.elim old (by unfold Added; omega)⟩,p⟩

theorem fresh2077 (t : Nat) : Live (2077+55296*t) ∧ Target (2077+55296*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 2077 55296 t
    (by unfold P53Three.AffineSafe; decide))

theorem fresh4125 (t : Nat) : Live (4125+55296*t) ∧ Target (4125+55296*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 4125 55296 t
    (by unfold P53Three.AffineSafe; decide))

end P53Local29
