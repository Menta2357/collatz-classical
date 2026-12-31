import K2Gate
namespace PrincipalJKL
open CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
theorem meetLift (i k r0 : Nat) (res : i%2^k=r0)
    (meet : orbit (X r0) k=orbit (Y r0) k)
    (cnt : oddCount (X r0) k=oddCount (Y r0) k+2) : orbit (X i) k = orbit (Y i) k := by
 have form : i=r0+2^k*(i/2^k) := by rw [←res,Nat.mod_add_div]
 generalize i/2^k=v at form
 subst i
 have hx : X (r0+2^k*v)=X r0+2^k*(3*v) := by unfold X; ring
 have hy : Y (r0+2^k*v)=Y r0+2^k*(27*v) := by unfold Y; ring
 rw [hx,hy,(R370Cut149.liftOrbit k (X r0) _).2,(R370Cut149.liftOrbit k (Y r0) _).2,meet,cnt,pow_add]
 ring

def D : Nat := 2307687492682145612680220590764487
theorem source (m R : Nat) (hm : 152 ≤ m) (hr : 3^1101*R+D=2^(m+114)) :
    (3^1101*R+D)%2^266=0 := by
 rw [hr, show m+114=266+(m-152) by omega, Nat.pow_add, Nat.mul_mod_right]

theorem contacts (R t K L : Nat) (guard : (3^1101*R+D)%2^266=0)
    (rt : R=323+512*t) (kt : K=5+9*t) (kl : X K=12+64*X L) :
    orbit (X K) 257=orbit (Y K) 257 ∧ orbit (X L) 204=orbit (Y L) 204 ∧
    Transfer K ∧ Transfer L := by
 have residues : K%2^257=170162734369157047000860982676471850651843527983816379509298821631508445857710 ∧ L%2^204=21614987716832443983973088129032172277538791724206131982818334 := by
   unfold X at kl
   let b : Nat := 71278360126213555615477207453644136902899982475008102878559820661546002278210907
   have eq : ((3^1101*R+D)*b)%2^266=0 := by
     rw [Nat.mul_mod,guard,Nat.zero_mul,Nat.zero_mod]
   rw [Nat.add_mul,Nat.mul_right_comm, Nat.add_mod, Nat.mul_mod (3^1101*b),
     show (3^1101*b)%2^266=1 by unfold b; decide +kernel,
     show (D*b)%2^266=29843330904447438252974360312926185043500167396125980713383633488552978886081725 by unfold D b; decide +kernel,
     Nat.one_mul,Nat.mod_mod] at eq
   rw [show (2:Nat)^266=118571099379011784113736688648896417641748464297615937576404566024103044751294464 by decide +kernel] at eq
   rw [show (2:Nat)^257=231584178474632390847141970017375815706539969331281128078915168015826259279872 by decide +kernel, show (2:Nat)^204=25711008708143844408671393477458601640355247900524685364822016 by decide +kernel]
   have er : R%118571099379011784113736688648896417641748464297615937576404566024103044751294464=88727768474564345860762328335970232598248296901489956863020932535550065865212739 := by omega
   have et := Nat.mod_add_div R 118571099379011784113736688648896417641748464297615937576404566024103044751294464
   rw [er] at et
   clear guard eq
   have ek : K=1559667805216951392083712802780726744891083343971503147982789829726466001536942+231584178474632390847141970017375815706539969331281128078915168015826259279872*(9*(R/118571099379011784113736688648896417641748464297615937576404566024103044751294464)) := by omega
   have el : L=24369809456514865501308012543448855388923177249554736687231091089476031274014+25711008708143844408671393477458601640355247900524685364822016*(1266637395197952*(R/118571099379011784113736688648896417641748464297615937576404566024103044751294464)) := by omega
   constructor
   · rw [ek,Nat.add_mul_mod_self_left]
   · rw [el,Nat.add_mul_mod_self_left]
 have a := meetLift K 257 _ residues.1 (by decide +kernel) (by decide +kernel)
 have b := meetLift L 204 _ residues.2 (by decide +kernel) (by decide +kernel)
 exact ⟨a,b,R370GlobalSync160.direct 257 K a,R370GlobalSync160.direct 204 L b⟩
end PrincipalJKL
