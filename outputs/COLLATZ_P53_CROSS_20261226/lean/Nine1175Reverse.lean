import Nine1175ReverseCore

namespace Nine1175Reverse
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Guard (k : Nat) : Prop := ∃ h b s l d : Nat,
  9≤h ∧ 4≤l ∧ b%2=1 ∧
  3*Nine1175Fast.q k+1=2*(1+4^h*b) ∧
  1+3^h*b=2*s ∧ s=1+4^l*d ∧ ReverseQ64.Terminal (3^l*d)

theorem mMod (h b s l d : Nat) (hl : 4≤l)
    (eq : 1+3^h*b=2*s) (seq : s=1+4^l*d) :
    (3^h*b)%256=1 := by
  have pow : 4^l=256*4^(l-4) := by
    calc
      4^l = 4^(4+(l-4)) := by congr 1; omega
      _ = 256*4^(l-4) := by rw [Nat.pow_add,show (4:Nat)^4=256 by decide]
  let v := 4^(l-4)*d
  have prod : 4^l*d=256*v := by rw [pow]; dsimp [v]; ac_rfl
  rw [seq,prod] at eq
  omega

theorem pay (k : Nat) (g : Guard k) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  obtain ⟨h,b,s,l,d,hh,hl,ob,eq,ms,seq,ok⟩ := g
  obtain ⟨u,qu⟩ := Nine1175Fast.normalIndex k h b hh eq
  have odd : Nine1175Fast.q k%2=1 := by rw [qu]; omega
  have terminal : Converges (3*(1+3^h*b)-2) → Converges (1+3^h*b) := by
    rw [ms]
    exact terminalFromS s l d seq ok
  have norm := normalizeFromTerminal h b terminal
  rw [show 1+3*(4^h*b)=3*(1+4^h*b)-2 by omega] at norm
  exact Shadow1175InverseNineV2.transferOfTerminal k
    (Nine1175H8.oddTerminal (Nine1175Fast.q k) (1+4^h*b) odd eq norm)

theorem outsideTable (k : Nat) (g : Guard k) : ¬Nine1175Table.New k := by
  obtain ⟨h,b,s,l,d,hh,hl,ob,eq,ms,seq,ok⟩ := g
  have m1 := mMod h b s l d hl ms seq
  rintro ⟨j,c,hj,eqj,phase⟩
  have pm : (3^j*c)%2=1 := by
    have pp := Nine1175Table.phaseOdd ((3^j*c)%256) phase
    omega
  have oc : c%2=1 := by
    by_cases z : c%2=1
    · exact z
    · have even : c%2=0 := by omega
      have ce : c=2*(c/2) := by omega
      rw [ce,show 3^j*(2*(c/2))=2*(3^j*(c/2)) by ac_rfl] at pm
      omega
  have pe : 4^h*b=4^j*c := by omega
  obtain ⟨he,be⟩ := Nine1175Table.uniqueOddFour h j b c pe ob oc
  subst j
  subst c
  rw [m1] at phase
  have no : ¬Nine1175Table.Phase 1 := by unfold Nine1175Table.Phase; decide
  exact no phase

theorem outside37 (k : Nat) (g : Guard k) : ¬Nine1175Table.Old37 k := by
  obtain ⟨h,b,s,l,d,hh,hl,ob,eq,ms,seq,ok⟩ := g
  have m1 := mMod h b s l d hl ms seq
  rintro ⟨j,c,hj,eqj,phase⟩
  have oc : c%2=1 := Nine1175Fast.oddCofactor j c phase
  have pe : 4^h*b=4^j*c := by omega
  obtain ⟨he,be⟩ := Nine1175Table.uniqueOddFour h j b c pe ob oc
  subst j
  subst c
  rw [m1] at phase
  omega

theorem cylinder (k : Nat) (g : Guard k) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) ∧
    ¬Nine1175Table.New k ∧ ¬Nine1175Table.Old37 k ∧
    ¬Shadow1175InverseNineV2.Guard k ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w k) ∧
    (∀ t, k≠Nine1175H8.k t) := by
  obtain ⟨h,b,s,l,d,hh,hl,ob,eq,ms,seq,ok⟩ := g
  have gg : Guard k := ⟨h,b,s,l,d,hh,hl,ob,eq,ms,seq,ok⟩
  exact ⟨pay k gg,outsideTable k gg,outside37 k gg,
    Nine1175Fast.outsideNine16 k h b hh eq,
    Nine1175Fast.outsideFour16 k h b hh eq,
    Nine1175Fast.outsideH8 k h b hh eq⟩

end Nine1175Reverse
