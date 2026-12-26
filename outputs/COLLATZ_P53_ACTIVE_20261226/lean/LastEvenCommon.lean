import EvenMod32Terminal
namespace LastEvenCommon
open CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open NexoGapSixSmall (Trail one28 one29 trail_sound trail_mod3 trail_le)
set_option maxHeartbeats 1000000

def Guard (s : Nat) : Prop := ∃ a, Trail s a ∧ s%3=2 ∧
  (a%134217728=1946428 ∨ a%134217728=1946429)

private theorem trans {a b c : Nat} (h : Trail a b) (k : Trail b c) : Trail a c := by
  induction h with
  | stop _ => exact k
  | step28 q r _ ih => exact Trail.step28 q c (ih k)
  | step29 q r _ ih => exact Trail.step29 q c (ih k)

private theorem class28 {a : Nat} (hm : a%134217728=1946428) (h3 : a%3=2) :
    ∃ t, a=270381884+402653184*t := by
  let k := a/134217728
  have hk : a=1946428+134217728*k := by dsimp [k];omega
  have km : k%3=2 := by
    have hmod := congrArg (fun x : Nat => x%3) hk
    change a%3=(1946428+134217728*k)%3 at hmod
    rw [Nat.add_mod,Nat.mul_mod] at hmod
    simp only [show 1946428%3=1 by decide, show 134217728%3=2 by decide,
      Nat.mod_mod] at hmod
    have kl : k%3<3 := Nat.mod_lt _ (by decide)
    clear hk hm
    omega
  refine ⟨k/3,?_⟩
  have ke : k=2+3*(k/3) := by
    calc k = k%3+3*(k/3) := (Nat.mod_add_div k 3).symm
      _ = 2+3*(k/3) := by rw [km]
  calc a = 1946428+134217728*k := hk
    _ = 270381884+402653184*(k/3) := by rw [ke]; omega

private theorem class29 {a : Nat} (hm : a%134217728=1946429) (h3 : a%3=2) :
    ∃ t, a=1946429+402653184*t := by
  let k := a/134217728
  have hk : a=1946429+134217728*k := by dsimp [k];omega
  have km : k%3=0 := by
    have hmod := congrArg (fun x : Nat => x%3) hk
    change a%3=(1946429+134217728*k)%3 at hmod
    rw [Nat.add_mod,Nat.mul_mod] at hmod
    simp only [show 1946429%3=2 by decide, show 134217728%3=2 by decide,
      Nat.mod_mod] at hmod
    have kl : k%3<3 := Nat.mod_lt _ (by decide)
    clear hk hm
    omega
  refine ⟨k/3,?_⟩
  have ke : k=3*(k/3) := by
    calc k = k%3+3*(k/3) := (Nat.mod_add_div k 3).symm
      _ = 3*(k/3) := by rw [km]; omega
  calc a = 1946429+134217728*k := hk
    _ = 1946429+402653184*(k/3) := by rw [ke]; omega

private theorem route28 (t : Nat) :
    Trail (270381884+402653184*t) (48*NexoEvenMod32.Even28.D t+2) := by
  have h1 := one28 (270381884+402653184*t) (228134717+339738624*t) (by omega) (by omega)
  have h2 := one29 (228134717+339738624*t) (192488669+286654464*t) (by omega) (by omega)
  have h3 := one29 (192488669+286654464*t) (162412316+241864704*t) (by omega) (by omega)
  have h4 := one28 (162412316+241864704*t) (137035394+204073344*t) (by omega) (by omega)
  have eq : 137035394+204073344*t=48*NexoEvenMod32.Even28.D t+2 := by
    dsimp [NexoEvenMod32.Even28.D];omega
  rw [←eq]
  exact trans h1 (trans h2 (trans h3 h4))

private theorem route29 (t : Nat) :
    Trail (1946429+402653184*t) (48*NexoEvenMod32.Even29.D t+2) := by
  have h1 := one29 (1946429+402653184*t) (1642301+339738624*t) (by omega) (by omega)
  have h2 := one29 (1642301+339738624*t) (1385693+286654464*t) (by omega) (by omega)
  have h3 := one29 (1385693+286654464*t) (1169180+241864704*t) (by omega) (by omega)
  have h4 := one28 (1169180+241864704*t) (986498+204073344*t) (by omega) (by omega)
  have eq : 986498+204073344*t=48*NexoEvenMod32.Even29.D t+2 := by
    dsimp [NexoEvenMod32.Even29.D];omega
  rw [←eq]
  exact trans h1 (trans h2 (trans h3 h4))

private theorem viaTrail {s a : Nat} (h : Trail s a)
    (terminal : Converges (a-6) → Converges a) :
    Converges (s-6) → Converges s := by
  have eq := trail_sound h
  intro hs
  have ha : Converges (a-6) := (Third29.cv _).mp (eq.1.mp ((Third29.cv _).mpr hs))
  exact (Third29.cv _).mp (eq.2.mpr ((Third29.cv _).mpr (terminal ha)))

theorem bridge (s org : Nat) (g : Guard s) (ho : 174*s ≤ org)
    (get : Get org) : Converges (s-6) → Converges s := by
  obtain ⟨a,h,hs,hm⟩ := g
  have ha := trail_mod3 h hs
  rcases hm with hm|hm
  · obtain ⟨t,rfl⟩ := class28 hm ha
    have tr := trans h (route28 t)
    have le := trail_le h
    have budget : 15000*NexoEvenMod32.Even28.D t ≤ org := by
      have bound : 15000*NexoEvenMod32.Even28.D t ≤ 174*(270381884+402653184*t) := by
        dsimp [NexoEvenMod32.Even28.D];omega
      omega
    exact viaTrail tr (NexoEvenMod32.Even28.terminal t org budget get)
  · obtain ⟨t,rfl⟩ := class29 hm ha
    have tr := trans h (route29 t)
    have le := trail_le h
    have budget : 15000*NexoEvenMod32.Even29.D t ≤ org := by
      have bound : 15000*NexoEvenMod32.Even29.D t ≤ 174*(1946429+402653184*t) := by
        dsimp [NexoEvenMod32.Even29.D];omega
      omega
    exact viaTrail tr (NexoEvenMod32.Even29.terminal t org budget get)
end LastEvenCommon
