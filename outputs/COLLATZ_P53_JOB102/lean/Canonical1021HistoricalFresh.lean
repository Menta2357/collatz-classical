import Job37CrossCycleChain229Delta
namespace Canonical1021HistoricalFresh
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def t : Nat := 17358837
def i : Nat := Q19Second.org t
theorem phase : i%2048=1021 := by decide +kernel
theorem same (s : Nat) (E : i=Q19Second.org s) : t=s := by
  dsimp only [i,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad] at E
  omega
theorem off167 (u : Nat) (E : i=K16Q64.A.at u) : False := by
  have P := phase
  rw [E] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem offCompression : ¬CompressionDelta.Updated i := by
  rintro (old|⟨s,G,E⟩)
  · exact (RepairDelta.unpaid1021).2 old
  · have S := same s E
    subst s
    obtain ⟨H,k,l,d,n,_,hl,_,hH,_,_,eq,_⟩ := G
    have H17 : 17≤H := by omega
    have dv : 131072∣2^H*d := Nat.dvd_trans (Nat.pow_dvd_pow 2 H17) (Nat.dvd_mul_right _ _)
    have ev : 2^H*d=6681743481924766481702891085021083136229376 := by
      change 128*(2^H*d)=9*95029240631818901073107784320299849048595569+7 at eq
      omega
    rw [ev] at dv
    exact (by decide : ¬131072∣6681743481924766481702891085021083136229376) dv
theorem offIndependent : ¬Independent469Delta.Updated i := by
  intro h
  have NP : i%2048≠1175 := by rw [phase]; decide
  exact offCompression (MinYRecCommonMiddleFresh.beforeMiddle i (.inr phase) ((MinYRecCommonLateFresh.beforeLate i NP).mp h))
theorem witness : LiveNow i ∧ ¬Job37CrossCycleChain229Delta.Updated i := by
  refine ⟨(RepairDelta.unpaid1021).1,?_⟩
  intro h
  rcases h with (((((((((((((((old|h20)|h21)|h22)|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31)|h32)|h33)|h36)|h37)
  · exact offIndependent old
  · obtain ⟨⟨u,E⟩,_,_⟩:=h20
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h21
    have H := same _ E
    unfold t MinYRecShadow2Wide145Active.t at H
    omega
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h22
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h24
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h25
    have H := same _ E
    unfold t MinYRec695Chain83Active.t at H
    omega
  · obtain ⟨⟨u,E⟩,_,_⟩:=h26
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h27
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h28
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h29
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h30
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h31
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h32
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h33
    exact off167 _ E
  · obtain ⟨⟨g,u,E⟩,_,_⟩:=h36
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h37
    exact off167 _ E
#print axioms witness
end Canonical1021HistoricalFresh
