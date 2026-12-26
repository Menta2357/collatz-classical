import ShadowOrientedAdaptiveLowQ
namespace ShadowOrientedModerateReverse
open Phase85Unweighted ShadowOrientedMinimum ShadowOrientedChecker ShadowOrientedAdaptiveLowQ
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
private theorem crtInt {a r M N K L u v : Int}
    (U : 9*(a-r)=M*K) (V : 4*(a-r)=N*L)
    (B : 9*N*u+4*M*v=1) :
    a = r+M*N*(u*K+v*L) := by
  have P : M*N*(u*K)=(9*N*u)*(a-r) := by
    calc
      _ = N*u*(M*K) := by ac_rfl
      _ = N*u*(9*(a-r)) := by rw [←U]
      _ = _ := by ac_rfl
  have Q : M*N*(v*L)=(4*M*v)*(a-r) := by
    calc
      _ = M*v*(N*L) := by ac_rfl
      _ = M*v*(4*(a-r)) := by rw [←V]
      _ = _ := by ac_rfl
  calc
    a = r+(a-r) := by omega
    _ = r+(9*N*u+4*M*v)*(a-r) := by rw [B,Int.one_mul]
    _ = r+M*N*(u*K+v*L) := by rw [Int.add_mul,←P,←Q,←Int.mul_add]
private theorem row2 (a : Nat) (E : a % 10368 = 753) : ¬Minimal a true := by
  let C := chunk0[0]
  have mem : C ∈ atlas := List.mem_append_left chunk1 (List.getElem_mem (by decide : 0<chunk0.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/10368)
  change ¬Minimal (753+10368*(a/10368)) true at H
  have K := Nat.mod_add_div a 10368
  rw [E] at K
  rwa [K] at H
private theorem guard2 (a c : Nat) (eq : 9*c=4*a+3) (phase : (4*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (4*(c%9))%9=8 := by
    rw [Nat.mul_mod 4 c 9] at phase
    exact phase
  have C : c%9=2 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-753)=128*(4*(((9*a+7)/512:Nat):Int)-53) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-753)=81*(((c/9:Nat):Int)-37) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*81*361+4*128*(-514)=1)
  rw [show (128:Int)*81=10368 by decide] at Z
  apply row2
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (10368:Int)) = (753:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

private theorem row3 (a : Nat) (E : a % 31104 = 9969) : ¬Minimal a true := by
  let C := chunk0[1]
  have mem : C ∈ atlas := List.mem_append_left chunk1 (List.getElem_mem (by decide : 1<chunk0.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/31104)
  change ¬Minimal (9969+31104*(a/31104)) true at H
  have K := Nat.mod_add_div a 31104
  rw [E] at K
  rwa [K] at H
private theorem guard3 (a c : Nat) (eq : 27*c=4*a+3) (phase : (8*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (8*(c%9))%9=8 := by
    rw [Nat.mul_mod 8 c 9] at phase
    exact phase
  have C : c%9=1 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-9969)=128*(4*(((9*a+7)/512:Nat):Int)-701) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-9969)=243*(((c/9:Nat):Int)-164) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*243*291+4*128*(-1243)=1)
  rw [show (128:Int)*243=31104 by decide] at Z
  apply row3
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (31104:Int)) = (9969:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

private theorem row4 (a : Nat) (E : a % 93312 = 23793) : ¬Minimal a true := by
  let C := chunk0[2]
  have mem : C ∈ atlas := List.mem_append_left chunk1 (List.getElem_mem (by decide : 2<chunk0.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/93312)
  change ¬Minimal (23793+93312*(a/93312)) true at H
  have K := Nat.mod_add_div a 93312
  rw [E] at K
  rwa [K] at H
private theorem guard4 (a c : Nat) (eq : 81*c=4*a+3) (phase : (16*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (7*(c%9))%9=8 := by
    rw [Nat.mul_mod 16 c 9] at phase
    exact phase
  have C : c%9=5 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-23793)=128*(4*(((9*a+7)/512:Nat):Int)-1673) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-23793)=729*(((c/9:Nat):Int)-130) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*729*97+4*128*(-1243)=1)
  rw [show (128:Int)*729=93312 by decide] at Z
  apply row4
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (93312:Int)) = (23793:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

private theorem row5 (a : Nat) (E : a % 1119744 = 511089) : ¬Minimal a true := by
  let C := chunk0[4]
  have mem : C ∈ atlas := List.mem_append_left chunk1 (List.getElem_mem (by decide : 4<chunk0.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/1119744)
  change ¬Minimal (511089+1119744*(a/1119744)) true at H
  have K := Nat.mod_add_div a 1119744
  rw [E] at K
  rwa [K] at H
private theorem guard5 (a c : Nat) (eq : 243*c=4*a+3) (phase : (32*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (5*(c%9))%9=8 := by
    rw [Nat.mul_mod 32 c 9] at phase
    exact phase
  have C : c%9=7 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-511089)=512*(1*(((9*a+7)/512:Nat):Int)-8984) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-511089)=2187*(((c/9:Nat):Int)-934) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*2187*203+4*512*(-1951)=1)
  rw [show (512:Int)*2187=1119744 by decide] at Z
  apply row5
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (1119744:Int)) = (511089:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

private theorem row6 (a : Nat) (E : a % 3359232 = 262257) : ¬Minimal a true := by
  let C := chunk0[5]
  have mem : C ∈ atlas := List.mem_append_left chunk1 (List.getElem_mem (by decide : 5<chunk0.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/3359232)
  change ¬Minimal (262257+3359232*(a/3359232)) true at H
  have K := Nat.mod_add_div a 3359232
  rw [E] at K
  rwa [K] at H
private theorem guard6 (a c : Nat) (eq : 729*c=4*a+3) (phase : (64*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (1*(c%9))%9=8 := by
    rw [Nat.mul_mod 64 c 9] at phase
    exact phase
  have C : c%9=8 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-262257)=512*(1*(((9*a+7)/512:Nat):Int)-4610) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-262257)=6561*(((c/9:Nat):Int)-159) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*6561*1433+4*512*(-41317)=1)
  rw [show (512:Int)*6561=3359232 by decide] at Z
  apply row6
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (3359232:Int)) = (262257:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

private theorem row7 (a : Nat) (E : a % 10077696 = 9966705) : ¬Minimal a true := by
  let C := chunk0[6]
  have mem : C ∈ atlas := List.mem_append_left chunk1 (List.getElem_mem (by decide : 6<chunk0.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/10077696)
  change ¬Minimal (9966705+10077696*(a/10077696)) true at H
  have K := Nat.mod_add_div a 10077696
  rw [E] at K
  rwa [K] at H
private theorem guard7 (a c : Nat) (eq : 2187*c=4*a+3) (phase : (128*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (2*(c%9))%9=8 := by
    rw [Nat.mul_mod 128 c 9] at phase
    exact phase
  have C : c%9=4 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-9966705)=512*(1*(((9*a+7)/512:Nat):Int)-175196) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-9966705)=19683*(((c/9:Nat):Int)-2025) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*19683*1843+4*512*(-159415)=1)
  rw [show (512:Int)*19683=10077696 by decide] at Z
  apply row7
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (10077696:Int)) = (9966705:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

private theorem row8 (a : Nat) (E : a % 30233088 = 24523377) : ¬Minimal a true := by
  let C := chunk0[7]
  have mem : C ∈ atlas := List.mem_append_left chunk1 (List.getElem_mem (by decide : 7<chunk0.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/30233088)
  change ¬Minimal (24523377+30233088*(a/30233088)) true at H
  have K := Nat.mod_add_div a 30233088
  rw [E] at K
  rwa [K] at H
private theorem guard8 (a c : Nat) (eq : 6561*c=4*a+3) (phase : (256*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (4*(c%9))%9=8 := by
    rw [Nat.mul_mod 256 c 9] at phase
    exact phase
  have C : c%9=2 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-24523377)=512*(1*(((9*a+7)/512:Nat):Int)-431075) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-24523377)=59049*(((c/9:Nat):Int)-1661) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*59049*1297+4*512*(-336562)=1)
  rw [show (512:Int)*59049=30233088 by decide] at Z
  apply row8
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (30233088:Int)) = (24523377:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

private theorem row9 (a : Nat) (E : a % 90699264 = 61474929) : ¬Minimal a true := by
  let C := chunk1[0]
  have mem : C ∈ atlas := List.mem_append_right chunk0 (List.getElem_mem (by decide : 0<chunk1.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/90699264)
  change ¬Minimal (61474929+90699264*(a/90699264)) true at H
  have K := Nat.mod_add_div a 90699264
  rw [E] at K
  rwa [K] at H
private theorem guard9 (a c : Nat) (eq : 19683*c=4*a+3) (phase : (512*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (8*(c%9))%9=8 := by
    rw [Nat.mul_mod 512 c 9] at phase
    exact phase
  have C : c%9=1 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-61474929)=512*(1*(((9*a+7)/512:Nat):Int)-1080614) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-61474929)=177147*(((c/9:Nat):Int)-1388) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*177147*1115+4*512*(-868003)=1)
  rw [show (512:Int)*177147=90699264 by decide] at Z
  apply row9
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (90699264:Int)) = (61474929:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

private theorem row10 (a : Nat) (E : a % 272097792 = 71552625) : ¬Minimal a true := by
  let C := chunk1[1]
  have mem : C ∈ atlas := List.mem_append_right chunk0 (List.getElem_mem (by decide : 1<chunk1.length))
  have H := ShadowOrientedAdaptiveLowQ.exclude C mem (a/272097792)
  change ¬Minimal (71552625+272097792*(a/272097792)) true at H
  have K := Nat.mod_add_div a 272097792
  rw [E] at K
  rwa [K] at H
private theorem guard10 (a c : Nat) (eq : 59049*c=4*a+3) (phase : (1024*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  have phase' : (7*(c%9))%9=8 := by
    rw [Nat.mul_mod 1024 c 9] at phase
    exact phase
  have C : c%9=5 := by
    clear phase h eq
    omega
  have K := Nat.mod_add_div (9*a+7) 512
  rw [h] at K
  have L := Nat.mod_add_div c 9
  rw [C] at L
  clear h phase phase' C
  have U : 9*((a:Int)-71552625)=512*(1*(((9*a+7)/512:Nat):Int)-1257761) := by
    clear eq L
    generalize (9*a+7)/512 = k at K ⊢
    omega
  have V : 4*((a:Int)-71552625)=531441*(((c/9:Nat):Int)-538) := by
    clear K U
    generalize c/9 = l at L ⊢
    omega
  have Z := crtInt U V (by decide : (9:Int)*531441*1737+4*512*(-4056649)=1)
  rw [show (512:Int)*531441=272097792 by decide] at Z
  apply row10
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod]
  change ((a:Int) % (272097792:Int)) = (71552625:Int)
  rw [Z, Int.add_mul_emod_self_left] <;> decide

theorem exclude {a q c : Nat} (lo : 2≤q) (hc : 0<c) (eq : 3^q*c=4*a+3) (phase : (2^q*c)%9=8) (h : (9*a+7)%512=0) : ¬Minimal a true := by
  by_cases hi : 11≤q
  · exact ShadowOrientedTernaryDeepCutOpt.excludeOpt hc eq true hi
  · have Q : q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 := by omega
    rcases Q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact guard2 a c eq phase h
    · exact guard3 a c eq phase h
    · exact guard4 a c eq phase h
    · exact guard5 a c eq phase h
    · exact guard6 a c eq phase h
    · exact guard7 a c eq phase h
    · exact guard8 a c eq phase h
    · exact guard9 a c eq phase h
    · exact guard10 a c eq phase h
end ShadowOrientedModerateReverse
