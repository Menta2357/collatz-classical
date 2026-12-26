import TailAllLiveScope
namespace TailPhase73Strict
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Phase73Extreme (route_0 route_1 route_2 route_3)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem block0 (t : Nat) (ih : ∀ j, NewDown (73+16384*t) j → Transfer j) : Transfer (73+16384*t) :=
  route_0 t
    (ih _ (AutoRank.sound weights522 ⟨73,16384,1777,393216⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨73,16384,14221,3145728⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨73,16384,95997,21233664⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨73,16384,42631,9437184⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨73,16384,10653,2359296⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨73,16384,1771,393216⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨73,16384,21261,4718592⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨73,16384,21255,4718592⟩ (by decide +kernel) t))

private theorem block1 (t : Nat) (ih : ∀ j, NewDown (2121+4096*t) j → Transfer j) : Transfer (2121+4096*t) :=
  route_1 t
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,114661,221184⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,14331,27648⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,203749,393216⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,5371,10368⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,85945,165888⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,3259435,6291456⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,4889145,9437184⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,1222267,2359296⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,407419,786432⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,1629625,3145728⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,2749881,5308416⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,4124821,7962624⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨2121,4096,458311,884736⟩ (by decide +kernel) t))

private theorem block2 (t : Nat) (ih : ∀ j, NewDown (4169+8192*t) j → Transfer j) : Transfer (4169+8192*t) :=
  route_2 t
    (ih _ (AutoRank.sound weights522 ⟨4169,8192,781,1536⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨4169,8192,2702041,5308416⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨4169,8192,12159187,23887872⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨4169,8192,1139923,2239488⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨4169,8192,1200903,2359296⟩ (by decide +kernel) t))

private theorem block3 (t : Nat) (ih : ∀ j, NewDown (8265+16384*t) j → Transfer j) : Transfer (8265+16384*t) :=
  route_3 t
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,198385,393216⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,1587085,3145728⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,14283771,28311552⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,3174169,6291456⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,4761223,9437184⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,1190301,2359296⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,1587067,3145728⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,148785,294912⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,7141713,14155776⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,16068855,31850496⟩ (by decide +kernel) t))
    (ih _ (AutoRank.sound weights522 ⟨8265,16384,892711,1769472⟩ (by decide +kernel) t))
theorem phase73_all (a : Nat) (ha : a%2048=73) (ih : ∀ j, NewDown a j → Transfer j) : Transfer a := by
  let s := a/2048
  by_cases h0 : s%8=0
  · have eq : a=73+16384*(s/8) := by dsimp [s] at *; omega
    rw [eq] at ih ⊢
    exact block0 (s/8) ih
  by_cases h1 : s%2=1
  · have eq : a=2121+4096*(s/2) := by dsimp [s] at *; omega
    rw [eq] at ih ⊢
    exact block1 (s/2) ih
  by_cases h2 : s%4=2
  · have eq : a=4169+8192*(s/4) := by dsimp [s] at *; omega
    rw [eq] at ih ⊢
    exact block2 (s/4) ih
  have eq : a=8265+16384*(s/8) := by dsimp [s] at *; omega
  rw [eq] at ih ⊢
  exact block3 (s/8) ih


#print axioms phase73_all
end TailPhase73Strict
