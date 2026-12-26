import Nine1175TableV2

namespace Nine1175Table
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem phaseOdd (r : Nat) (hr : Phase r) : r%2=1 := by
  unfold Phase at hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst r <;> decide

theorem hit8 (m : Nat) (phase : Phase (m%256)) :
    Shadow1175Inverse1607.Hit (1+m) := by
  let r := m%256
  let t := m/256
  have rep : m=r+256*t := by dsimp [r,t]; omega
  have H := meet_sound ⟨3*r+1,768⟩ 8 ⟨r+1,256⟩ 8 (table r phase) t
  change orbit (3*r+1+768*t) 8=orbit (r+1+256*t) 8 at H
  rw [show 3*r+1+768*t=3*(1+m)-2 by omega,
      show r+1+256*t=1+m by omega] at H
  unfold Shadow1175Inverse1607.Hit
  change orbit (3*(1+m)-2) (8+8)=orbit (1+m) (8+8)
  rw [orbit_add,orbit_add]
  exact congrArg (fun x => orbit x 8) H

theorem transfer (k h b : Nat) (hh : 9≤h)
    (eq : 3*Nine1175Fast.q k+1=2*(1+4^h*b))
    (phase : Phase ((3^h*b)%256)) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  obtain ⟨u,qu⟩ := Nine1175Fast.normalIndex k h b hh eq
  have odd : Nine1175Fast.q k%2=1 := by rw [qu]; omega
  have norm := Shadow1175Inverse1607.inverseNormalize h b (hit8 (3^h*b) phase)
  have left : 1+3*(4^h*b)=3*(1+4^h*b)-2 := by omega
  rw [left] at norm
  exact Shadow1175InverseNineV2.transferOfTerminal k
    (Nine1175H8.oddTerminal (Nine1175Fast.q k) (1+4^h*b) odd eq norm)

theorem cylinder (k h b : Nat) (hh : 9≤h)
    (eq : 3*Nine1175Fast.q k+1=2*(1+4^h*b))
    (phase : Phase ((3^h*b)%256)) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) ∧
    ¬Shadow1175InverseNineV2.Guard k ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w k) :=
  ⟨transfer k h b hh eq phase,
   Nine1175Fast.outsideNine16 k h b hh eq,
   Nine1175Fast.outsideFour16 k h b hh eq⟩

end Nine1175Table
