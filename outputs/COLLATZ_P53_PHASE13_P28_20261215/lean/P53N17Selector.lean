import P53N17Routes0
import P53N17Routes1
import P53N17Routes2
import P53N17Routes3
import P53N17Routes4

namespace P53N17
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U)
open P53Flex (a)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem cover (r : Nat) :
    r%4=1 ∨
    r%8=3 ∨
    r%8=7 ∨
    r%8=0 ∨
    r%32=2 ∨
    r%32=4 ∨
    r%32=10 ∨
    r%32=12 ∨
    r%32=14 ∨
    r%32=18 ∨
    r%32=20 ∨
    r%32=26 ∨
    r%32=28 ∨
    r%32=30 ∨
    r%64=6 ∨
    r%64=38 ∨
    r%64=54 ∨
    r%128=22 ∨
    r%128=86 := by
  have residues : ∀ x : Fin 128,
    x.val%4=1 ∨
    x.val%8=3 ∨
    x.val%8=7 ∨
    x.val%8=0 ∨
    x.val%32=2 ∨
    x.val%32=4 ∨
    x.val%32=10 ∨
    x.val%32=12 ∨
    x.val%32=14 ∨
    x.val%32=18 ∨
    x.val%32=20 ∨
    x.val%32=26 ∨
    x.val%32=28 ∨
    x.val%32=30 ∨
    x.val%64=6 ∨
    x.val%64=38 ∨
    x.val%64=54 ∨
    x.val%128=22 ∨
    x.val%128=86 := by
    decide +kernel
  have h := residues ⟨r%128, Nat.mod_lt _ (by decide)⟩
  change (r%128)%4=1 ∨
    (r%128)%8=3 ∨
    (r%128)%8=7 ∨
    (r%128)%8=0 ∨
    (r%128)%32=2 ∨
    (r%128)%32=4 ∨
    (r%128)%32=10 ∨
    (r%128)%32=12 ∨
    (r%128)%32=14 ∨
    (r%128)%32=18 ∨
    (r%128)%32=20 ∨
    (r%128)%32=26 ∨
    (r%128)%32=28 ∨
    (r%128)%32=30 ∨
    (r%128)%64=6 ∨
    (r%128)%64=38 ∨
    (r%128)%64=54 ∨
    (r%128)%128=22 ∨
    (r%128)%128=86 at h
  rw [Nat.mod_mod_of_dvd r (show 4 ∣ 128 by decide),
      Nat.mod_mod_of_dvd r (show 8 ∣ 128 by decide),
      Nat.mod_mod_of_dvd r (show 32 ∣ 128 by decide),
      Nat.mod_mod_of_dvd r (show 64 ∣ 128 by decide),
      Nat.mod_mod_of_dvd r (show 128 ∣ 128 by decide)] at h
  exact h

theorem allRoutes (r : Nat) (ih : Local (1001813+4194304*r)) :
    Transfer (1001813+4194304*r) := by
  rcases cover r with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : 1001813+4194304*r=5196117+16777216*(r/4) := by omega
    rw [eq] at ih ⊢
    exact row1mod4 (r/4) ih
  · have eq : 1001813+4194304*r=13584725+33554432*(r/8) := by omega
    rw [eq] at ih ⊢
    exact row3mod8 (r/8) ih
  · have eq : 1001813+4194304*r=30361941+33554432*(r/8) := by omega
    rw [eq] at ih ⊢
    exact row7mod8 (r/8) ih
  · have eq : 1001813+4194304*r=1001813+33554432*(r/8) := by omega
    rw [eq] at ih ⊢
    exact row0mod8 (r/8) ih
  · have eq : 1001813+4194304*r=9390421+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row2mod32 (r/32) ih
  · have eq : 1001813+4194304*r=17779029+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row4mod32 (r/32) ih
  · have eq : 1001813+4194304*r=42944853+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row10mod32 (r/32) ih
  · have eq : 1001813+4194304*r=51333461+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row12mod32 (r/32) ih
  · have eq : 1001813+4194304*r=59722069+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row14mod32 (r/32) ih
  · have eq : 1001813+4194304*r=76499285+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row18mod32 (r/32) ih
  · have eq : 1001813+4194304*r=84887893+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row20mod32 (r/32) ih
  · have eq : 1001813+4194304*r=110053717+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row26mod32 (r/32) ih
  · have eq : 1001813+4194304*r=118442325+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row28mod32 (r/32) ih
  · have eq : 1001813+4194304*r=126830933+134217728*(r/32) := by omega
    rw [eq] at ih ⊢
    exact row30mod32 (r/32) ih
  · have eq : 1001813+4194304*r=26167637+268435456*(r/64) := by omega
    rw [eq] at ih ⊢
    exact row6mod64 (r/64) ih
  · have eq : 1001813+4194304*r=160385365+268435456*(r/64) := by omega
    rw [eq] at ih ⊢
    exact row38mod64 (r/64) ih
  · have eq : 1001813+4194304*r=227494229+268435456*(r/64) := by omega
    rw [eq] at ih ⊢
    exact row54mod64 (r/64) ih
  · have eq : 1001813+4194304*r=93276501+536870912*(r/128) := by omega
    rw [eq] at ih ⊢
    exact row22mod128 (r/128) ih
  · have eq : 1001813+4194304*r=361711957+536870912*(r/128) := by omega
    rw [eq] at ih ⊢
    exact row86mod128 (r/128) ih

theorem n17restricted (r : Nat) (ih : Local (a (17+128*r))) :
    Transfer (a (17+128*r)) := by
  have eq : a (17+128*r)=1001813+4194304*r := by unfold a; omega
  rw [eq] at ih ⊢
  exact allRoutes r ih

theorem n17mod128 (r : Nat) (ih : IH (a (17+128*r))) :
    Transfer (a (17+128*r)) :=
  n17restricted r (ofIH ih)
end P53N17
