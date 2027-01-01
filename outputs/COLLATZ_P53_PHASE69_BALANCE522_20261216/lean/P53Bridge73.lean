import P53Terminal

namespace P53Balance
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192

def origin (t : Nat) := 73+1048576*t
def aux (t : Nat) := 13+196608*t
def weights522 := P53Local521.weights ++ [⟨2048,73,16386⟩]
def rows522 := P53Local521.rows ++ [⟨73,1048576,13,196608⟩]
def newRank := AutoRank.rank weights522
def NewDown (a j : Nat) := 4096*newRank j < 729*newRank a

theorem size522 : rows522.length=522 := by rfl
theorem verified522 : rows522.all (AutoRank.check weights522) = true := by decide +kernel
theorem wf522 : WellFounded (AutoRank.Edge rows522) := AutoRank.wellFounded verified522
theorem noCycle522 (i : Nat) : ¬Relation.TransGen (AutoRank.Edge rows522) i i :=
  AutoRank.noCycle verified522 i

theorem scaleFloor (w : Nat) (slope : 4096*15553*196608 ≤ 729*w*1048576) :
    16386 ≤ w := by omega

theorem switchDown (t : Nat) : NewDown (origin t) (aux t) :=
  AutoRank.contraction verified522
    ⟨⟨73,1048576,13,196608⟩,List.mem_append_right _ (by simp),t,rfl,rfl⟩

theorem leftA (t : Nat) :
    Path (X (origin t)) 7 (47+663552*t) 3 49 "OEEOOEE" := by
  have b : Path 221 7 47 3 49 "OEEOOEE" := by unfold Path; decide +kernel
  rw [show X (origin t)=221+3145728*t by unfold origin X; omega]
  exact liftAffine (z:=24576) b (by decide) (by decide) t

theorem leftB (t : Nat) :
    Path (X (aux t)) 3 (47+663552*t) 2 7 "OEO" := by
  have b : Path 41 3 47 2 7 "OEO" := by unfold Path; decide +kernel
  rw [show X (aux t)=41+589824*t by unfold aux X; omega]
  exact liftAffine (z:=73728) b (by decide) (by decide) t

theorem rightA (t : Nat) :
    Path (Y (origin t)) 20 (38+531441*t) 9 657035 "OOOEOEOEOOEEEEEOEEEO" := by
  have b : Path 1991 20 38 9 657035 "OOOEOEOEOOEEEEEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (origin t)=1991+28311552*t by unfold origin Y; omega]
  exact liftAffine (z:=27) b (by decide) (by decide) t

theorem rightB (t : Nat) :
    Path (Y (aux t)) 16 (38+531441*t) 8 56237 "OOEEOEOEEOOEOOEE" := by
  have b : Path 371 16 38 8 56237 "OOEEOEOEEOOEOOEE" := by unfold Path; decide +kernel
  rw [show Y (aux t)=371+5308416*t by unfold aux Y; omega]
  exact liftAffine (z:=81) b (by decide) (by decide) t

theorem switch (t : Nat) : Transfer (origin t) ↔ Transfer (aux t) := by
  unfold Transfer
  rw [P53Three.meeting (leftA t) (leftB t), P53Three.meeting (rightA t) (rightB t)]

theorem pricedExample : Route 73 [13] ∧ NewDown 73 13 := by
  refine ⟨⟨1048576,by decide,Chain.step (e:=196608) (by decide) ?_ (.finish ?_)⟩,switchDown 0⟩
  · exact fromBooks (leftA 0) (leftA 1) (leftB 0) (leftB 1)
  · exact fromBooks (rightB 0) (rightB 1) (rightA 0) (rightA 1)

/-- This callback is restricted to the current parent outside the ENTIRE
    sector 73, with all recursive prices charged at the original index. -/
def Restricted (i : Nat) :=
  ∀ j, Live j → j%2048≠73 → NewDown i j → Transfer j

theorem leaf73 (t b d : Nat) (ih : Restricted (origin t))
    (ok : P53N17.Allowed b d)
    (key : b%2048=1345 ∨ b%2048=1695 ∨ b%2048=221 ∨ b%2048=93)
    (step : d*96%2048=0)
    (mem : (⟨13,2048,b,d⟩ : Four.Row) ∈ P53Local521.rows) :
    Transfer (b+d*(96*t)) := by
  let j := b+d*(96*t)
  have coeff : j%2048=b%2048 := by
    unfold j
    rw [← Nat.mul_assoc,Nat.add_mod,Nat.mul_mod (d*96),step,Nat.zero_mul,Nat.zero_mod,
        Nat.add_zero,Nat.mod_mod]
  have first := switchDown t
  have second : NewDown (aux t) j := AutoRank.contraction verified522
    ⟨⟨13,2048,b,d⟩,List.mem_append_left _ mem,96*t,rfl,by change 13+196608*t=13+2048*(96*t); omega⟩
  have full : NewDown (origin t) j := by unfold NewDown at *; omega
  by_cases ng : Fusion701Pruned.NeighborGuard j
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct j
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed j
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have hu : P53Three.U j := P53Flex.uOfFlex (P53Flex.affineFlex b d (96*t) ok.1) ng direct fav
  have off : PhaseSeven.Off j := by unfold PhaseSeven.Off; omega
  have good : P53Local345.Allowed j :=
    ⟨⟨⟨⟨⟨hu,off,by omega,by omega⟩,by omega⟩,by omega,by omega⟩,
      by unfold P53Local322.Target; omega⟩,by omega,by omega⟩
  obtain ⟨need,cut,_⟩ := P53Local345.admissible good
  have old : ¬CollatzResidualBase0Rank0P53Phase39_677.Prior j :=
    fun h => h.elim cut (fun q => q.elim good.2.1 good.2.2)
  apply ih j _ (by omega) full
  exact ⟨⟨⟨⟨⟨⟨need,fun h => h.elim old (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; omega)⟩,
    by unfold P53Local29.Target; omega⟩,by unfold P53Local376.Target; omega⟩,
    by unfold P53Local43.Target; omega⟩,by unfold P53Local49.Target; omega⟩,
    by unfold P53Local521.Target; omega⟩

/-- Only the historical paths are imported, never the older exterior. -/
theorem bridge73 (t : Nat) (ih : Restricted (origin t)) : Transfer (origin t) := by
  apply (switch t).mpr
  rw [show aux t=13+2048*(96*t) by unfold aux; omega]
  intro hx
  have x1 := (P53Three.meeting (Phase13.p00 (96*t)) (Phase13.p01 (96*t))).mp hx
  have y1 := leaf73 t 1345 196608 ih (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=212) rfl) x1
  have x2 := (P53Three.meeting (Phase13.p02 (96*t)) (Phase13.p03 (96*t))).mp y1
  have y2 := leaf73 t 24223 3538944 ih (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=213) rfl) x2
  have x3 := (P53Three.meeting (Phase13.p04 (96*t)) (Phase13.p05 (96*t))).mp y2
  have y3 := leaf73 t 2269 331776 ih (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=214) rfl) x3
  have x4 := (P53Three.meeting (Phase13.p06 (96*t)) (Phase13.p07 (96*t))).mp y3
  have y4 := leaf73 t 93 13824 ih (by decide) (by decide) (by decide)
    (List.mem_of_getElem? (i:=215) rfl) x4
  exact (P53Three.meeting (Phase13.p08 (96*t)) (Phase13.p09 (96*t))).mp y4

theorem bridgeExterior (t : Nat) (ext : ∀ j, Live j → j%2048≠73 → Transfer j) :
    Transfer (origin t) := bridge73 t (fun j hj off _ => ext j hj off)

end P53Balance
