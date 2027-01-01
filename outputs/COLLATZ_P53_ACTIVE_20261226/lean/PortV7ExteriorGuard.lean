import PortV7Veto205WideKernel
namespace PortV7ExteriorGuard
open CollatzCharacterBridge.CoberturaInverted
open CentralBridge
open PortNightSeparation
set_option maxHeartbeats 15000000

def extra : List (Nat×Nat) := [(113749,196608),(15445,196608),(198045,221184),(187677,221184),(170397,221184),(133533,221184),(40221,221184),(15801,221184),(14073,221184),(17403,294912),(52219,1769472),(342289,463856467968),(105,143327232),(2053,463856467968)]
def rows := oldRows ++ extra
theorem removed_in (i : Nat) (h : Blind2.Removed i) : Has rows i := by
  rcases h with (((old|⟨⟨p,t⟩,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩
  · obtain ⟨r, hr, u, eu⟩ := old_in i old
    exact ⟨r, List.mem_append_left _ hr, u, eu⟩
  · cases p
    · exact ⟨(113749,196608), List.mem_append_right _ (by decide : (113749,196608) ∈ extra), t, e⟩
    · exact ⟨(15445,196608), List.mem_append_right _ (by decide : (15445,196608) ∈ extra), t, e⟩
    · exact ⟨(198045,221184), List.mem_append_right _ (by decide : (198045,221184) ∈ extra), t, e⟩
    · exact ⟨(187677,221184), List.mem_append_right _ (by decide : (187677,221184) ∈ extra), t, e⟩
    · exact ⟨(170397,221184), List.mem_append_right _ (by decide : (170397,221184) ∈ extra), t, e⟩
    · exact ⟨(133533,221184), List.mem_append_right _ (by decide : (133533,221184) ∈ extra), t, e⟩
    · exact ⟨(40221,221184), List.mem_append_right _ (by decide : (40221,221184) ∈ extra), t, e⟩
    · exact ⟨(15801,221184), List.mem_append_right _ (by decide : (15801,221184) ∈ extra), t, e⟩
    · exact ⟨(14073,221184), List.mem_append_right _ (by decide : (14073,221184) ∈ extra), t, e⟩
    · exact ⟨(17403,294912), List.mem_append_right _ (by decide : (17403,294912) ∈ extra), t, e⟩
    · exact ⟨(52219,1769472), List.mem_append_right _ (by decide : (52219,1769472) ∈ extra), t, e⟩
  · exact ⟨(342289,463856467968), List.mem_append_right _ (by decide : (342289,463856467968) ∈ extra), t, e⟩
  · exact ⟨(105,143327232), List.mem_append_right _ (by decide : (105,143327232) ∈ extra), t, e⟩
  · exact ⟨(2053,463856467968), List.mem_append_right _ (by decide : (2053,463856467968) ∈ extra), t, e⟩

def Avoids (b d : Nat) : Prop :=
  rows.all (fun r => decide (b%Nat.gcd d r.2 ≠ r.1%Nat.gcd d r.2)) = true
theorem notRemoved (b d t : Nat) (h : Avoids b d) : ¬ Blind2.Removed (b+d*t) :=
  fun hr => disjoint rows b d t h (removed_in _ hr)

theorem exterior (b d t : Nat) (ext : PortV7Veto205WideR2M4.Exterior)
    (h : Avoids b d) (hp : b%Nat.gcd d 2048 ≠ 1021%Nat.gcd d 2048)
    (hl : LiveNow (b+d*t)) : Transfer (b+d*t) :=
  ext _ hl (notRemoved b d t h) (P53Three.affineAvoid (t:=t) hp)

end PortV7ExteriorGuard

