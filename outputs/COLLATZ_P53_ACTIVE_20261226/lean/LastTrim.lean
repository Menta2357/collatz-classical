import Q19Last
namespace LastTrim
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org u x z target highZ)
open P53Balance (NewDown weights522)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

def leaf : Prog := ⟨19803093995189625253178128189984404261129,23622739081234139748069694897937596809216⟩
def low : Prog := ⟨z.at 13734,z.d*16384⟩
def high : Prog := ⟨highZ.at 13734,highZ.d*16384⟩
def Guard (t : Nat) := ∃ v, t=13734+16384*v
def Extra (t : Nat) := Guard t ∧ ¬Q19Last.Last t

private theorem org_at (t : Nat) : org t = Q19Second.A+Q19Second.D*t := by
  unfold org Q19Mask.org Q19Mask.w u Q19Second.A Q19Second.D Q19Mask.A Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
  omega

theorem price (v : Nat) : NewDown (org (13734+16384*v)) (leaf.at v) := by
  rw [org_at]
  have eq : Q19Second.A+Q19Second.D*(13734+16384*v) =
      (Q19Second.A+Q19Second.D*13734)+(Q19Second.D*16384)*v := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [eq]
  exact AutoRank.sound weights522 ⟨Q19Second.A+Q19Second.D*13734,Q19Second.D*16384,leaf.a,leaf.d⟩ (by decide +kernel) v

theorem phase (v : Nat) : leaf.at v%2048=265 ∧ leaf.at v%27=12 := by dsimp [leaf,Prog.at];omega

theorem transfer (v : Nat) (get : Get (org (13734+16384*v))) : Transfer (org (13734+16384*v)) := by
  have ph : leaf.at v%2048≠167 ∧ leaf.at v%2048≠1021 := by have p := phase v;omega
  have paid := Q19Exact.payExact (p:=leaf) (w:=v) (by decide +kernel) (by decide +kernel) (price v) ph (by decide +kernel) get
  have l := shift_meet low 1 (xp leaf) 7 (by decide +kernel) v
  have r := shift_meet (yp leaf) 20 high 14 (by decide +kernel) v
  rw [xp_at,show low.at v=z.at (13734+16384*v) by dsimp [low,z,Prog.at];omega] at l
  rw [yp_at,show high.at v=highZ.at (13734+16384*v) by dsimp [high,highZ,z,Prog.at];omega] at r
  have f := shift_meet x 2 z 0 (by decide +kernel) (13734+16384*v)
  have g := shift_meet highZ 0 target 2 (by decide +kernel) (13734+16384*v)
  exact Q19Last.transfer_of_bridge _ get (fun a => g (r (paid (l (f a)))))

theorem result (t : Nat) (h : Guard t) : LiveNow (org t) ∧ ¬K17FirstTwo.Candidate (org t) ∧ (Get (org t) → Transfer (org t)) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨(Rest28Mixed.fresh (Q19Mask.w (u _))).1,(Rest28Mixed.fresh (Q19Mask.w (u _))).2,transfer v⟩

theorem sibling (v : Nat) : Extra (30118+65536*v) ∧ Extra (46502+65536*v) ∧ Extra (62886+65536*v) := by
  refine ⟨⟨⟨1+4*v,by omega⟩,?_⟩,⟨⟨2+4*v,by omega⟩,?_⟩,⟨⟨3+4*v,by omega⟩,?_⟩⟩ <;>
    rintro (⟨w,e⟩|⟨w,e⟩|⟨w,e⟩) <;> omega
end LastTrim
