import ShadowBurdaRational13Strict
namespace ShadowBurdaRational13StrictNetV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open ShadowBurdaRational13 ShadowBurdaRational13Strict
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
def Guard (i : Nat) : Prop :=
  i%3≠2 ∧ i%54≠9 ∧ ∃ t u w : Nat,
    i=row127.root.at t ∧ 13*row127.base.at t=4+16^8*u ∧ 13*w=4+3^8*u

theorem bad127 : entries.all (fun e => decide (e.phase≠127 ∨
    (¬ShadowBurdaRational13Low.good 6 e ∧ ¬ShadowBurdaRational13Low.good 7 e ∧
     ¬ShadowBurdaRational13Low.good 8 e)))=true := by decide +kernel
theorem noLow (t : Nat) : ¬ShadowBurdaRational13LowNetV2.Guard (row127.root.at t) := by
  rintro ⟨_,_,e,em,s,q,u,w,eq,hq,ok,_,_⟩
  have ep := congrArg (fun n : Nat => n%2048) eq
  change row127.root.at t%2048=e.root.at s%2048 at ep
  rw [ShadowBurdaRational13NetV2.phase row127 row127_mem t,ShadowBurdaRational13NetV2.phase e em s] at ep
  have C := of_decide_eq_true (List.all_eq_true.mp bad127 e em)
  change 127=e.phase at ep
  have no := C.resolve_left (by omega)
  rcases hq with h|h|h <;> subst q
  · exact no.1 ok
  · exact no.2.1 ok
  · exact no.2.2 ok

theorem net (i : Nat) (g : Guard i) :
    LiveNow i ∧ ¬CompressionDelta.Updated i ∧
    i%2048≠1037 ∧ i%2048≠1663 ∧ i%2048≠471 ∧ i%2048≠1175 ∧
    ¬ShadowBurdaThreeBank.Guard i ∧ ¬ShadowBurdaAdjacentAdaptiveV3.Guard i ∧
    ¬ShadowBurdaAdjacentEvenV2.Guard i ∧ ¬ShadowBurdaRational13LowNetV2.Guard i ∧
    (StrictGet i → Transfer i) := by
  obtain ⟨h3,h54,t,u,w,rfl,E,R⟩ := g
  have safe := ShadowBurdaGenericCheck.sound 127 (by decide +kernel)
  have eq := ShadowBurdaRational13NetV2.rootForm row127 row127_mem t
  change row127.root.at t=ShadowBurdaGenericFreshV2.a 127 (row127.root.a/2048+(row127.root.d/2048)*t) at eq
  rw [eq] at h3 h54
  obtain ⟨l,c,x,y,z,v⟩ := ShadowBurdaGenericFreshV2.net _ _ safe h3 h54
  rw [←eq] at l c x y z v
  refine ⟨l,c,x,y,z,v,ShadowBurdaRational13NetV2.outsideThree row127 row127_mem t,?_,?_,noLow t,paid127 t u w E R⟩
  · intro G
    obtain ⟨_,_,f,fm,s,p,h,b,eq,_,_,_,_,_⟩ := G
    exact ShadowBurdaRational13NetV2.offAdj row127 row127_mem t f fm s eq
  · intro G
    obtain ⟨_,_,f,fm,s,h,b,eq,_,_,_,_,_,_⟩ := G
    exact ShadowBurdaRational13NetV2.offAdj row127 row127_mem t f fm s eq

theorem family :
    ∃ t₀ : Nat, t₀<2^(4*8+11) ∧
      (∀ v : Nat, let i := row127.root.at (t₀+2^(4*8+11)*v)
        i%3≠2 → i%54≠9 → Guard i ∧ ¬ShadowBurdaRational13NetV2.Guard i ∧
          ¬ShadowBurdaRational13CheapNet.Guard i ∧ ¬ShadowBurdaRational13LowNetV2.Guard i) ∧
      (∃ v : Nat, v<3 ∧ Guard (row127.root.at (t₀+2^(4*8+11)*v)) ∧
        ¬ShadowBurdaRational13NetV2.Guard (row127.root.at (t₀+2^(4*8+11)*v)) ∧
        ¬ShadowBurdaRational13CheapNet.Guard (row127.root.at (t₀+2^(4*8+11)*v)) ∧
        ¬ShadowBurdaRational13LowNetV2.Guard (row127.root.at (t₀+2^(4*8+11)*v))) := by
  obtain ⟨t0,lt,all⟩ := ShadowBurdaRational13HistoricalCRTV2.uniform row127 row127_mem 8 19 (by decide) rfl
  have A : ∀ v : Nat, let i:=row127.root.at (t0+2^(4*8+11)*v)
      i%3≠2 → i%54≠9 → Guard i ∧ ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i ∧ ¬ShadowBurdaRational13LowNetV2.Guard i := by
    intro v
    dsimp only
    intro h3 h54
    obtain ⟨u,w,E,W,rr⟩ := all v
    exact ⟨⟨h3,h54,_,u,w,rfl,E,W⟩,ShadowBurdaRational13HistoricalCRTV2.notOld row127 row127_mem _ 8 u w E W rr,
      ShadowBurdaRational13LowNetV2.notHigher row127 row127_mem _ 8 u w E W rr (by decide),noLow _⟩
  refine ⟨t0,lt,A,?_⟩
  let d:=row127.root.d*2^(4*8+11)
  have mod : d%3=1 ∨ d%3=2 := by decide
  obtain ⟨v,hv,E⟩ := ShadowBurdaAdjacentCRTV3.trit (row127.root.at t0) d mod
  have E' : row127.root.at (t0+2^(4*8+11)*v)%3=1 := by
    have ex : row127.root.at (t0+2^(4*8+11)*v)=row127.root.at t0+d*v := by
      simp [Prog.at,d,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
    rw [ex,E]
  exact ⟨v,hv,A v (by omega) (by omega)⟩
end ShadowBurdaRational13StrictNetV2
