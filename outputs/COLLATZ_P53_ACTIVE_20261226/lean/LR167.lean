import CollatzResidualBase0Rank0P53No1001_149
import PortNightLive
namespace LR167
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
def a (s : Nat) := 1082131523751+142657607172096*s
private theorem alive (t : Nat) : LiveNow (a t) ∧ ¬Net15.Removed (a t) := by
  have hp : PortNightLive.InPhase ((a t)%2048) := by unfold PortNightLive.InPhase a; omega
  obtain ⟨hl,ho⟩ := PortNightLive.alive 1082131523751 142657607172096 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hp (by omega)
  refine ⟨hl,?_⟩
  rintro (old|⟨⟨p,v⟩,eq⟩)
  · exact ho old
  · have ht := Net15.target_phase p v
    have dis : ¬PortNightLive.InPhase (Net15.phase p) := by
      cases p <;> unfold PortNightLive.InPhase Net15.phase <;> decide
    change a t=Net15.target p v at eq
    exact dis (by rwa [←ht,←eq])

theorem fresh (s : Nat) : LiveNow (a s) ∧ ¬Joint1001.Candidate (a s) := by
  obtain ⟨hl,ho⟩ := alive s
  refine ⟨hl,?_⟩
  have hp : a s % 2048 = 167 := by unfold a; omega
  rintro (old|uv)
  rcases old with old|⟨t,eq⟩
  · rcases old with old|⟨t,eq⟩
    · rcases old with old|⟨t,eq⟩
      · rcases old with old|⟨t,eq⟩
        · rcases old with old|⟨t,eq⟩
          · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with old|⟨t,eq⟩
            · rcases old with old|⟨t,eq⟩
              · rcases old with (old|⟨t,eq⟩)|⟨t,eq⟩
                · rcases old with prev|⟨⟨p,v⟩,eq⟩
                  · exact ho prev
                  · change a s=Net11.target p v at eq
                    rw [eq,Net11.target_phase] at hp
                    cases p <;> simp [Net11.phase] at hp
                · unfold Down273.J at eq; omega
                · unfold Down273.A at eq; omega
              · unfold Blind2.O at eq; omega
            · omega
          · unfold Full2065.a at eq; omega
        · unfold Full2065.c at eq; omega
      · unfold No1873.k at eq; omega
    · unfold No1793.p at eq; omega
  · unfold No1793.q at eq; omega
  · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
    · unfold No1855.u at eq; omega
    · unfold No1855.v at eq; omega

def origin (b d : Nat) : Prog :=
  ⟨a (2+81*b),142657607172096*81*d⟩
theorem value (b d t : Nat) : (origin b d).at t = a (2+81*(b+d*t)) := by
  simp only [origin,Prog.at,a,Nat.mul_add,Nat.mul_assoc]
  omega
def OK (b h : Nat) : Prop :=
  h ≤ 20 ∧ b < 2^h ∧ meet (xp (origin b (2^h))) (28+h)
    (yp (origin b (2^h))) (28+h) = true
def Cut (i : Nat) := ∃ b h t, OK b h ∧ i=(origin b (2^h)).at t
def Candidate (i : Nat) := Joint1001.Candidate i ∨ Cut i
theorem pay {i : Nat} (hc : Cut i) : Transfer i := by
  obtain ⟨b,h,t,⟨_,_,e⟩,rfl⟩ := hc
  have r := shift_meet _ _ _ _ e t
  rw [xp_at,yp_at] at r
  exact r
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,hn,o|c⟩
    · exact (hn o).elim
    · exact c
  · intro c
    refine ⟨?_,?_,.inr c⟩ <;> obtain ⟨b,h,t,_,rfl⟩ := c <;> rw [value]
    · exact (fresh _).1
    · exact (fresh _).2
theorem remaining_iff : CollatzResidualBase0Rank0P53No1001_149.Remaining0 ↔ Rest Candidate := by
  constructor
  · intro r i hl hn
    exact r i hl (fun o => hn (.inl o))
  · intro r i hl hn
    by_cases c : Cut i
    · exact pay c
    · exact r i hl (fun z => z.elim hn c)
theorem sample : OK 456 11 ∧ OK 1013 13 := by
  unfold OK
  decide +kernel
end LR167
