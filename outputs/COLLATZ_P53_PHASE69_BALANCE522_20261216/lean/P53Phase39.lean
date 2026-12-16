import P53Rank353
import CollatzResidualBase0Rank0P53Phase33_37

namespace P53Local353
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Local345 (Meet move)
open CollatzResidualBase0Rank0P53Phase33_37 (Prior)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Target (i : Nat) := i%2048=39
def Live (i : Nat) := P53Weighted.Need i ∧ ¬(Prior i ∨ Holdout37.Target i)
def Exterior : Prop := ∀ j, Live j → ¬Target j → Transfer j
def IH (a : Nat) : Prop :=
  ∀ j, Live j → ¬Target j → 4096 * rank j < 729 * rank a → Transfer j
def Use (a j : Nat) : Prop :=
  AutoRank.Edge rows j a ∧ ¬Target j ∧ (P53Local345.Allowed j ∨ Transfer j)

theorem pay {a j : Nat} (ih : IH a) (ok : Use a j) : Transfer j := by
  obtain ⟨edge,no39,allowed|done⟩ := ok
  · obtain ⟨need,cut,_⟩ := P53Local345.admissible allowed
    exact ih j ⟨need,fun h => h.elim cut (fun q => q.elim allowed.2.1 allowed.2.2)⟩
      no39 (contraction edge)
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


theorem path0 (t : Nat) :
    Path (X (39+2048*t)) 6 (152+7776*t) 4 89 "OOOEEO" := by
  have base : Path 119 6 152 4 89 "OOOEEO" := by
    unfold Path; decide +kernel
  rw [show X (39+2048*t)=119+6144*t by unfold X; omega]
  exact liftAffine (z:=96) base (by decide) (by decide) t

theorem path1 (t : Nat) :
    Path (X (2881+147456*t)) 9 (152+7776*t) 2 19 "OEEEOEEEE" := by
  have base : Path 8645 9 152 2 19 "OEEEOEEEE" := by
    unfold Path; decide +kernel
  rw [show X (2881+147456*t)=8645+442368*t by unfold X; omega]
  exact liftAffine (z:=864) base (by decide) (by decide) t

theorem path2 (t : Nat) :
    Path (Y (2881+147456*t)) 0 (77807+3981312*t) 0 0 "" := by
  have base : Path 77807 0 77807 0 0 "" := by
    unfold Path; decide +kernel
  rw [show Y (2881+147456*t)=77807+3981312*t by unfold Y; omega]
  exact liftAffine (z:=3981312) base (by decide) (by decide) t

theorem path3 (t : Nat) :
    Path (X (23053+1179648*t)) 3 (77807+3981312*t) 2 7 "OEO" := by
  have base : Path 69161 3 77807 2 7 "OEO" := by
    unfold Path; decide +kernel
  rw [show X (23053+1179648*t)=69161+3538944*t by unfold X; omega]
  exact liftAffine (z:=442368) base (by decide) (by decide) t

theorem path4 (t : Nat) :
    Path (Y (23053+1179648*t)) 17 (1154+59049*t) 5 1495 "OOEEOEOEEEOEEEEEE" := by
  have base : Path 622451 17 1154 5 1495 "OOEEOEOEEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (23053+1179648*t)=622451+31850496*t by unfold Y; omega]
  exact liftAffine (z:=243) base (by decide) (by decide) t

theorem path5 (t : Nat) :
    Path (X (2877+147456*t)) 14 (1154+59049*t) 7 26765 "OEOOEOEEEEOOEO" := by
  have base : Path 8633 14 1154 7 26765 "OEOOEOEEEEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (2877+147456*t)=8633+442368*t by unfold X; omega]
  exact liftAffine (z:=27) base (by decide) (by decide) t

theorem path6 (t : Nat) :
    Path (Y (2877+147456*t)) 12 (4610+236196*t) 5 1703 "OOEEEOEEOOEE" := by
  have base : Path 77699 12 4610 5 1703 "OOEEEOEEOOEE" := by
    unfold Path; decide +kernel
  rw [show Y (2877+147456*t)=77699+3981312*t by unfold Y; omega]
  exact liftAffine (z:=972) base (by decide) (by decide) t

theorem path7 (t : Nat) :
    Path (X (61369+3145728*t)) 18 (4610+236196*t) 8 544691 "OEEOEOEEEOEEOEOOEO" := by
  have base : Path 184109 18 4610 8 544691 "OEEOEOEEEOEEOEOOEO" := by
    unfold Path; decide +kernel
  rw [show X (61369+3145728*t)=184109+9437184*t by unfold X; omega]
  exact liftAffine (z:=36) base (by decide) (by decide) t

theorem path8 (t : Nat) :
    Path (Y (61369+3145728*t)) 18 (512+26244*t) 4 2105 "OOOEEEEEEEEOEEEEEE" := by
  have base : Path 1656983 18 512 4 2105 "OOOEEEEEEEEOEEEEEE" := by
    unfold Path; decide +kernel
  rw [show Y (61369+3145728*t)=1656983+84934656*t by unfold Y; omega]
  exact liftAffine (z:=324) base (by decide) (by decide) t

theorem path9 (t : Nat) :
    Path (Y (39+2048*t)) 9 (512+26244*t) 5 1405 "OEOEEEOOO" := by
  have base : Path 1073 9 512 5 1405 "OEOEEEOOO" := by
    unfold Path; decide +kernel
  rw [show Y (39+2048*t)=1073+55296*t by unfold Y; omega]
  exact liftAffine (z:=108) base (by decide) (by decide) t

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
    (mem : (⟨a,p,b,d⟩ : Four.Row) ∈ extra) :
    Use (a+p*t) (b+d*t) := by
  refine ⟨edgeNew _ mem t,P53Three.affineAvoid n39,?_⟩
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
  exact Or.inl ⟨⟨old,un⟩,P53Three.affineAvoid n33,P53Three.affineAvoid n37⟩

private theorem join {lim x y z k l o p b e : Nat} {w v : String}
    (lft : Path x k z o b w) (rgt : Path y l z p e v)
    (kl : k≤lim) (ll : l≤lim) : Meet lim x y :=
  ⟨k,l,z,o,p,b,e,w,v,kl,ll,lft,rgt⟩

theorem route39 (t : Nat) : Route (39+2048*t) 18 (X (39+2048*t)) 4 := by
  refine Route.step (join (path0 t) (path1 t) (by decide) (by decide)) ?_ ?_
  · exact source 39 2048 t 2881 147456
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=0) rfl)
  refine Route.step (join (path2 t) (path3 t) (by decide) (by decide)) ?_ ?_
  · exact source 39 2048 t 23053 1179648
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=1) rfl)
  refine Route.step (join (path4 t) (path5 t) (by decide) (by decide)) ?_ ?_
  · exact source 39 2048 t 2877 147456
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=2) rfl)
  refine Route.step (join (path6 t) (path7 t) (by decide) (by decide)) ?_ ?_
  · exact source 39 2048 t 61369 3145728
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (List.mem_of_getElem? (i:=3) rfl)
  exact Route.finish (join (path8 t) (path9 t) (by decide) (by decide))

theorem phase39 (a : Nat) (p : Target a) (ih : IH a) : Transfer a := by
  unfold Target at p
  have form : a=39+2048*(a/2048) := by omega
  rw [form] at ih ⊢
  exact runRoute ih (route39 _)

theorem strictCalls (a : Nat) (p : Target a)
    (ih : ∀ j, Live j → ¬Target j → rank j < rank a → Transfer j) : Transfer a :=
  phase39 a p (fun j live off down => ih j live off (by omega))

theorem fromExterior (ext : Exterior) (a : Nat) (p : Target a) : Transfer a :=
  phase39 a p (fun j live off _ => ext j live off)

theorem freshOfSafe {i : Nat} (p : i%2048=39) (hs : P53Three.Safe i) :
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
  exact ⟨⟨need,fun h => h.elim cut (fun q => q.elim ok.2.1 ok.2.2)⟩,p⟩

theorem fresh (t : Nat) : Live (39+55296*t) ∧ Target (39+55296*t) :=
  freshOfSafe (by omega) (P53Three.affineSafe 39 55296 t
    (by unfold P53Three.AffineSafe; decide))

end P53Local353
