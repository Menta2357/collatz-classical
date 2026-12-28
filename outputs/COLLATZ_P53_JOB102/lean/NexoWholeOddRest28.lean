import NexoUniformIx2Final149
import NexoUniformIx2Bridge
import NexoPaletteTripleCommonBank
namespace NexoWholeOddRest28
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def root (w : Nat) := NexoShared29Bank.O.at w
theorem p149ex (w : Nat) (h : w%274877906944=91840773361) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O NexoUniformIx2Final149.ex).at (w/274877906944) = root w := by
    change 10976344567366118397+11673330234144325632*91840773361+3208740581827705672538529988608*(w/274877906944) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O NexoUniformIx2Final149.ex).at (w/274877906944)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.wholeExceptional (w/274877906944) G
  rw [E] at p
  exact p
theorem p149_38 (w : Nat) (h : w%274877906944=229279726833) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨229279726833,38⟩).at (w/274877906944) = root w := by
    change 10976344567366118397+11673330234144325632*229279726833+3208740581827705672538529988608*(w/274877906944) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨229279726833,38⟩).at (w/274877906944)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨229279726833,38⟩ (by decide +kernel) (w/274877906944) G
  rw [E] at p
  exact p
theorem branch149_38 (w : Nat) (h : w%137438953472=91840773361) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%274877906944=91840773361
  · exact p149ex w hc get
  · have hr : w%274877906944=229279726833 := by omega
    exact p149_38 w hr get
theorem p149_37 (w : Nat) (h : w%137438953472=23121296625) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨23121296625,37⟩).at (w/137438953472) = root w := by
    change 10976344567366118397+11673330234144325632*23121296625+1604370290913852836269264994304*(w/137438953472) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨23121296625,37⟩).at (w/137438953472)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨23121296625,37⟩ (by decide +kernel) (w/137438953472) G
  rw [E] at p
  exact p
theorem branch149_37 (w : Nat) (h : w%68719476736=23121296625) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%137438953472=91840773361
  · exact branch149_38 w hc get
  · have hr : w%137438953472=23121296625 := by omega
    exact p149_37 w hr get
theorem p149_36 (w : Nat) (h : w%68719476736=57481034993) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨57481034993,36⟩).at (w/68719476736) = root w := by
    change 10976344567366118397+11673330234144325632*57481034993+802185145456926418134632497152*(w/68719476736) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨57481034993,36⟩).at (w/68719476736)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨57481034993,36⟩ (by decide +kernel) (w/68719476736) G
  rw [E] at p
  exact p
theorem branch149_36 (w : Nat) (h : w%34359738368=23121296625) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%68719476736=23121296625
  · exact branch149_37 w hc get
  · have hr : w%68719476736=57481034993 := by omega
    exact p149_36 w hr get
theorem p149_35 (w : Nat) (h : w%34359738368=5941427441) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨5941427441,35⟩).at (w/34359738368) = root w := by
    change 10976344567366118397+11673330234144325632*5941427441+401092572728463209067316248576*(w/34359738368) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨5941427441,35⟩).at (w/34359738368)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨5941427441,35⟩ (by decide +kernel) (w/34359738368) G
  rw [E] at p
  exact p
theorem branch149_35 (w : Nat) (h : w%17179869184=5941427441) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%34359738368=23121296625
  · exact branch149_36 w hc get
  · have hr : w%34359738368=5941427441 := by omega
    exact p149_35 w hr get
theorem p149_34 (w : Nat) (h : w%17179869184=14531362033) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨14531362033,34⟩).at (w/17179869184) = root w := by
    change 10976344567366118397+11673330234144325632*14531362033+200546286364231604533658124288*(w/17179869184) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨14531362033,34⟩).at (w/17179869184)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨14531362033,34⟩ (by decide +kernel) (w/17179869184) G
  rw [E] at p
  exact p
theorem branch149_34 (w : Nat) (h : w%8589934592=5941427441) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%17179869184=5941427441
  · exact branch149_35 w hc get
  · have hr : w%17179869184=14531362033 := by omega
    exact p149_34 w hr get
theorem p149_33 (w : Nat) (h : w%8589934592=1646460145) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨1646460145,33⟩).at (w/8589934592) = root w := by
    change 10976344567366118397+11673330234144325632*1646460145+100273143182115802266829062144*(w/8589934592) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨1646460145,33⟩).at (w/8589934592)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨1646460145,33⟩ (by decide +kernel) (w/8589934592) G
  rw [E] at p
  exact p
theorem branch149_33 (w : Nat) (h : w%4294967296=1646460145) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%8589934592=5941427441
  · exact branch149_34 w hc get
  · have hr : w%8589934592=1646460145 := by omega
    exact p149_33 w hr get
theorem p149_32 (w : Nat) (h : w%4294967296=3793943793) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨3793943793,32⟩).at (w/4294967296) = root w := by
    change 10976344567366118397+11673330234144325632*3793943793+50136571591057901133414531072*(w/4294967296) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨3793943793,32⟩).at (w/4294967296)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨3793943793,32⟩ (by decide +kernel) (w/4294967296) G
  rw [E] at p
  exact p
theorem branch149_32 (w : Nat) (h : w%2147483648=1646460145) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%4294967296=1646460145
  · exact branch149_33 w hc get
  · have hr : w%4294967296=3793943793 := by omega
    exact p149_32 w hr get
theorem p149_31 (w : Nat) (h : w%2147483648=572718321) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨572718321,31⟩).at (w/2147483648) = root w := by
    change 10976344567366118397+11673330234144325632*572718321+25068285795528950566707265536*(w/2147483648) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨572718321,31⟩).at (w/2147483648)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨572718321,31⟩ (by decide +kernel) (w/2147483648) G
  rw [E] at p
  exact p
theorem branch149_31 (w : Nat) (h : w%1073741824=572718321) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%2147483648=1646460145
  · exact branch149_32 w hc get
  · have hr : w%2147483648=572718321 := by omega
    exact p149_31 w hr get
theorem p149_30 (w : Nat) (h : w%1073741824=35847409) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨35847409,30⟩).at (w/1073741824) = root w := by
    change 10976344567366118397+11673330234144325632*35847409+12534142897764475283353632768*(w/1073741824) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨35847409,30⟩).at (w/1073741824)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨35847409,30⟩ (by decide +kernel) (w/1073741824) G
  rw [E] at p
  exact p
theorem branch149_30 (w : Nat) (h : w%536870912=35847409) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%1073741824=572718321
  · exact branch149_31 w hc get
  · have hr : w%1073741824=35847409 := by omega
    exact p149_30 w hr get
theorem p149_29 (w : Nat) (h : w%536870912=304282865) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨304282865,29⟩).at (w/536870912) = root w := by
    change 10976344567366118397+11673330234144325632*304282865+6267071448882237641676816384*(w/536870912) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨304282865,29⟩).at (w/536870912)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨304282865,29⟩ (by decide +kernel) (w/536870912) G
  rw [E] at p
  exact p
theorem branch149_29 (w : Nat) (h : w%268435456=35847409) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%536870912=35847409
  · exact branch149_30 w hc get
  · have hr : w%536870912=304282865 := by omega
    exact p149_29 w hr get
theorem p149_28 (w : Nat) (h : w%268435456=170065137) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨170065137,28⟩).at (w/268435456) = root w := by
    change 10976344567366118397+11673330234144325632*170065137+3133535724441118820838408192*(w/268435456) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨170065137,28⟩).at (w/268435456)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨170065137,28⟩ (by decide +kernel) (w/268435456) G
  rw [E] at p
  exact p
theorem branch149_28 (w : Nat) (h : w%134217728=35847409) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%268435456=35847409
  · exact branch149_29 w hc get
  · have hr : w%268435456=170065137 := by omega
    exact p149_28 w hr get
theorem p149_27 (w : Nat) (h : w%134217728=102956273) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨102956273,27⟩).at (w/134217728) = root w := by
    change 10976344567366118397+11673330234144325632*102956273+1566767862220559410419204096*(w/134217728) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨102956273,27⟩).at (w/134217728)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨102956273,27⟩ (by decide +kernel) (w/134217728) G
  rw [E] at p
  exact p
theorem branch149_27 (w : Nat) (h : w%67108864=35847409) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%134217728=35847409
  · exact branch149_28 w hc get
  · have hr : w%134217728=102956273 := by omega
    exact p149_27 w hr get
theorem p149_26 (w : Nat) (h : w%67108864=2292977) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨2292977,26⟩).at (w/67108864) = root w := by
    change 10976344567366118397+11673330234144325632*2292977+783383931110279705209602048*(w/67108864) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨2292977,26⟩).at (w/67108864)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨2292977,26⟩ (by decide +kernel) (w/67108864) G
  rw [E] at p
  exact p
theorem branch149_26 (w : Nat) (h : w%33554432=2292977) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%67108864=35847409
  · exact branch149_27 w hc get
  · have hr : w%67108864=2292977 := by omega
    exact p149_26 w hr get
theorem p149_25 (w : Nat) (h : w%33554432=19070193) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨19070193,25⟩).at (w/33554432) = root w := by
    change 10976344567366118397+11673330234144325632*19070193+391691965555139852604801024*(w/33554432) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨19070193,25⟩).at (w/33554432)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨19070193,25⟩ (by decide +kernel) (w/33554432) G
  rw [E] at p
  exact p
theorem branch149_25 (w : Nat) (h : w%16777216=2292977) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%33554432=2292977
  · exact branch149_26 w hc get
  · have hr : w%33554432=19070193 := by omega
    exact p149_25 w hr get
theorem p149_24 (w : Nat) (h : w%16777216=10681585) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨10681585,24⟩).at (w/16777216) = root w := by
    change 10976344567366118397+11673330234144325632*10681585+195845982777569926302400512*(w/16777216) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨10681585,24⟩).at (w/16777216)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨10681585,24⟩ (by decide +kernel) (w/16777216) G
  rw [E] at p
  exact p
theorem branch149_24 (w : Nat) (h : w%8388608=2292977) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%16777216=2292977
  · exact branch149_25 w hc get
  · have hr : w%16777216=10681585 := by omega
    exact p149_24 w hr get
theorem p149_23 (w : Nat) (h : w%8388608=6487281) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨6487281,23⟩).at (w/8388608) = root w := by
    change 10976344567366118397+11673330234144325632*6487281+97922991388784963151200256*(w/8388608) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨6487281,23⟩).at (w/8388608)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨6487281,23⟩ (by decide +kernel) (w/8388608) G
  rw [E] at p
  exact p
theorem branch149_23 (w : Nat) (h : w%4194304=2292977) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%8388608=2292977
  · exact branch149_24 w hc get
  · have hr : w%8388608=6487281 := by omega
    exact p149_23 w hr get
theorem p149_22 (w : Nat) (h : w%4194304=195825) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨195825,22⟩).at (w/4194304) = root w := by
    change 10976344567366118397+11673330234144325632*195825+48961495694392481575600128*(w/4194304) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨195825,22⟩).at (w/4194304)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨195825,22⟩ (by decide +kernel) (w/4194304) G
  rw [E] at p
  exact p
theorem branch149_22 (w : Nat) (h : w%2097152=195825) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%4194304=2292977
  · exact branch149_23 w hc get
  · have hr : w%4194304=195825 := by omega
    exact p149_22 w hr get
theorem p149_21 (w : Nat) (h : w%2097152=1244401) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨1244401,21⟩).at (w/2097152) = root w := by
    change 10976344567366118397+11673330234144325632*1244401+24480747847196240787800064*(w/2097152) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨1244401,21⟩).at (w/2097152)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨1244401,21⟩ (by decide +kernel) (w/2097152) G
  rw [E] at p
  exact p
theorem branch149_21 (w : Nat) (h : w%1048576=195825) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%2097152=195825
  · exact branch149_22 w hc get
  · have hr : w%2097152=1244401 := by omega
    exact p149_21 w hr get
theorem p149_20 (w : Nat) (h : w%1048576=720113) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨720113,20⟩).at (w/1048576) = root w := by
    change 10976344567366118397+11673330234144325632*720113+12240373923598120393900032*(w/1048576) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨720113,20⟩).at (w/1048576)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨720113,20⟩ (by decide +kernel) (w/1048576) G
  rw [E] at p
  exact p
theorem branch149_20 (w : Nat) (h : w%524288=195825) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%1048576=195825
  · exact branch149_21 w hc get
  · have hr : w%1048576=720113 := by omega
    exact p149_20 w hr get
theorem p149_19 (w : Nat) (h : w%524288=457969) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨457969,19⟩).at (w/524288) = root w := by
    change 10976344567366118397+11673330234144325632*457969+6120186961799060196950016*(w/524288) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨457969,19⟩).at (w/524288)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨457969,19⟩ (by decide +kernel) (w/524288) G
  rw [E] at p
  exact p
theorem branch149_19 (w : Nat) (h : w%262144=195825) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%524288=195825
  · exact branch149_20 w hc get
  · have hr : w%524288=457969 := by omega
    exact p149_19 w hr get
theorem p149_18 (w : Nat) (h : w%262144=64753) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨64753,18⟩).at (w/262144) = root w := by
    change 10976344567366118397+11673330234144325632*64753+3060093480899530098475008*(w/262144) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨64753,18⟩).at (w/262144)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨64753,18⟩ (by decide +kernel) (w/262144) G
  rw [E] at p
  exact p
theorem branch149_18 (w : Nat) (h : w%131072=64753) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%262144=195825
  · exact branch149_19 w hc get
  · have hr : w%262144=64753 := by omega
    exact p149_18 w hr get
theorem p149_17 (w : Nat) (h : w%131072=130289) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨130289,17⟩).at (w/131072) = root w := by
    change 10976344567366118397+11673330234144325632*130289+1530046740449765049237504*(w/131072) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨130289,17⟩).at (w/131072)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨130289,17⟩ (by decide +kernel) (w/131072) G
  rw [E] at p
  exact p
theorem branch149_17 (w : Nat) (h : w%65536=64753) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%131072=64753
  · exact branch149_18 w hc get
  · have hr : w%131072=130289 := by omega
    exact p149_17 w hr get
theorem p149_16 (w : Nat) (h : w%65536=31985) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨31985,16⟩).at (w/65536) = root w := by
    change 10976344567366118397+11673330234144325632*31985+765023370224882524618752*(w/65536) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨31985,16⟩).at (w/65536)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨31985,16⟩ (by decide +kernel) (w/65536) G
  rw [E] at p
  exact p
theorem branch149_16 (w : Nat) (h : w%32768=31985) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%65536=64753
  · exact branch149_17 w hc get
  · have hr : w%65536=31985 := by omega
    exact p149_16 w hr get
theorem p149_15 (w : Nat) (h : w%32768=15601) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨15601,15⟩).at (w/32768) = root w := by
    change 10976344567366118397+11673330234144325632*15601+382511685112441262309376*(w/32768) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨15601,15⟩).at (w/32768)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨15601,15⟩ (by decide +kernel) (w/32768) G
  rw [E] at p
  exact p
theorem branch149_15 (w : Nat) (h : w%16384=15601) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%32768=31985
  · exact branch149_16 w hc get
  · have hr : w%32768=15601 := by omega
    exact p149_15 w hr get
theorem p149_14 (w : Nat) (h : w%16384=7409) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨7409,14⟩).at (w/16384) = root w := by
    change 10976344567366118397+11673330234144325632*7409+191255842556220631154688*(w/16384) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨7409,14⟩).at (w/16384)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨7409,14⟩ (by decide +kernel) (w/16384) G
  rw [E] at p
  exact p
theorem branch149_14 (w : Nat) (h : w%8192=7409) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%16384=15601
  · exact branch149_15 w hc get
  · have hr : w%16384=7409 := by omega
    exact p149_14 w hr get
theorem p149_13 (w : Nat) (h : w%8192=3313) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨3313,13⟩).at (w/8192) = root w := by
    change 10976344567366118397+11673330234144325632*3313+95627921278110315577344*(w/8192) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨3313,13⟩).at (w/8192)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨3313,13⟩ (by decide +kernel) (w/8192) G
  rw [E] at p
  exact p
theorem branch149_13 (w : Nat) (h : w%4096=3313) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%8192=7409
  · exact branch149_14 w hc get
  · have hr : w%8192=3313 := by omega
    exact p149_13 w hr get
theorem p149_12 (w : Nat) (h : w%4096=1265) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨1265,12⟩).at (w/4096) = root w := by
    change 10976344567366118397+11673330234144325632*1265+47813960639055157788672*(w/4096) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨1265,12⟩).at (w/4096)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨1265,12⟩ (by decide +kernel) (w/4096) G
  rw [E] at p
  exact p
theorem branch149_12 (w : Nat) (h : w%2048=1265) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%4096=3313
  · exact branch149_13 w hc get
  · have hr : w%4096=1265 := by omega
    exact p149_12 w hr get
theorem p149_11 (w : Nat) (h : w%2048=241) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨241,11⟩).at (w/2048) = root w := by
    change 10976344567366118397+11673330234144325632*241+23906980319527578894336*(w/2048) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨241,11⟩).at (w/2048)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨241,11⟩ (by decide +kernel) (w/2048) G
  rw [E] at p
  exact p
theorem branch149_11 (w : Nat) (h : w%1024=241) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%2048=1265
  · exact branch149_12 w hc get
  · have hr : w%2048=241 := by omega
    exact p149_11 w hr get
theorem p149_10 (w : Nat) (h : w%1024=753) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨753,10⟩).at (w/1024) = root w := by
    change 10976344567366118397+11673330234144325632*753+11953490159763789447168*(w/1024) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨753,10⟩).at (w/1024)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨753,10⟩ (by decide +kernel) (w/1024) G
  rw [E] at p
  exact p
theorem branch149_10 (w : Nat) (h : w%512=241) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%1024=241
  · exact branch149_11 w hc get
  · have hr : w%1024=753 := by omega
    exact p149_10 w hr get
theorem p149_9 (w : Nat) (h : w%512=497) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨497,9⟩).at (w/512) = root w := by
    change 10976344567366118397+11673330234144325632*497+5976745079881894723584*(w/512) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨497,9⟩).at (w/512)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨497,9⟩ (by decide +kernel) (w/512) G
  rw [E] at p
  exact p
theorem branch149_9 (w : Nat) (h : w%256=241) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%512=241
  · exact branch149_10 w hc get
  · have hr : w%512=497 := by omega
    exact p149_9 w hr get
theorem p149_8 (w : Nat) (h : w%256=113) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨113,8⟩).at (w/256) = root w := by
    change 10976344567366118397+11673330234144325632*113+2988372539940947361792*(w/256) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨113,8⟩).at (w/256)) := by rw [E]; exact get
  have p := NexoUniformIx2Final149.paid ⟨113,8⟩ (by decide +kernel) (w/256) G
  rw [E] at p
  exact p
theorem branch149_8 (w : Nat) (h : w%128=113) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%256=241
  · exact branch149_9 w hc get
  · have hr : w%256=113 := by omega
    exact p149_8 w hr get
theorem cover_0_3 (w : Nat) (h : w%8=0) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨0,3⟩).at (w/8) = root w := by
    change 10976344567366118397+11673330234144325632*0+93386641873154605056*(w/8) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨0,3⟩).at (w/8)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨0,3⟩ (by decide +kernel) (w/8) G
  rw [E] at p
  exact p
theorem cover_4_7 (w : Nat) (h : w%128=4) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨4,7⟩).at (w/128) = root w := by
    change 10976344567366118397+11673330234144325632*4+1494186269970473680896*(w/128) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨4,7⟩).at (w/128)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨4,7⟩ (by decide +kernel) (w/128) G
  rw [E] at p
  exact p
theorem cover_68_7 (w : Nat) (h : w%128=68) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨68,7⟩).at (w/128) = root w := by
    change 10976344567366118397+11673330234144325632*68+1494186269970473680896*(w/128) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨68,7⟩).at (w/128)) := by rw [E]; exact get
  have p := NexoUniformIx2Historical.whole68 (w/128) G
  rw [E] at p
  exact p
theorem cover_4_6 (w : Nat) (h : w%64=4) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%128=4
  · exact cover_4_7 w hc get
  · have hr : w%128=68 := by omega
    exact cover_68_7 w hr get
theorem cover_36_6 (w : Nat) (h : w%64=36) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨36,6⟩).at (w/64) = root w := by
    change 10976344567366118397+11673330234144325632*36+747093134985236840448*(w/64) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨36,6⟩).at (w/64)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨36,6⟩ (by decide +kernel) (w/64) G
  rw [E] at p
  exact p
theorem cover_4_5 (w : Nat) (h : w%32=4) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%64=4
  · exact cover_4_6 w hc get
  · have hr : w%64=36 := by omega
    exact cover_36_6 w hr get
theorem cover_20_5 (w : Nat) (h : w%32=20) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨20,5⟩).at (w/32) = root w := by
    change 10976344567366118397+11673330234144325632*20+373546567492618420224*(w/32) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨20,5⟩).at (w/32)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨20,5⟩ (by decide +kernel) (w/32) G
  rw [E] at p
  exact p
theorem cover_4_4 (w : Nat) (h : w%16=4) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%32=4
  · exact cover_4_5 w hc get
  · have hr : w%32=20 := by omega
    exact cover_20_5 w hr get
theorem cover_12_4 (w : Nat) (h : w%16=12) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨12,4⟩).at (w/16) = root w := by
    change 10976344567366118397+11673330234144325632*12+186773283746309210112*(w/16) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨12,4⟩).at (w/16)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨12,4⟩ (by decide +kernel) (w/16) G
  rw [E] at p
  exact p
theorem cover_4_3 (w : Nat) (h : w%8=4) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%16=4
  · exact cover_4_4 w hc get
  · have hr : w%16=12 := by omega
    exact cover_12_4 w hr get
theorem cover_0_2 (w : Nat) (h : w%4=0) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%8=0
  · exact cover_0_3 w hc get
  · have hr : w%8=4 := by omega
    exact cover_4_3 w hr get
theorem cover_2_4 (w : Nat) (h : w%16=2) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoPaletteChainBank.lift NexoPaletteChainBank.O ⟨2,4,1,15,32⟩).at (w/16) = root w := by
    change 10976344567366118397+11673330234144325632*2+186773283746309210112*(w/16) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoPaletteChainBank.lift NexoPaletteChainBank.O ⟨2,4,1,15,32⟩).at (w/16)) := by rw [E]; exact get
  have p := NexoPaletteChainBank.paid ⟨2,4,1,15,32⟩ (by decide +kernel) (w/16) G
  rw [E] at p
  exact p
theorem cover_10_5 (w : Nat) (h : w%32=10) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨10,5⟩).at (w/32) = root w := by
    change 10976344567366118397+11673330234144325632*10+373546567492618420224*(w/32) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨10,5⟩).at (w/32)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨10,5⟩ (by decide +kernel) (w/32) G
  rw [E] at p
  exact p
theorem cover_26_7 (w : Nat) (h : w%128=26) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Historical.O ⟨26,7⟩).at (w/128) = root w := by
    change 10976344567366118397+11673330234144325632*26+1494186269970473680896*(w/128) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Historical.O ⟨26,7⟩).at (w/128)) := by rw [E]; exact get
  have p := NexoUniformIx2Historical.whole26 (w/128) G
  rw [E] at p
  exact p
theorem cover_90_7 (w : Nat) (h : w%128=90) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨90,7⟩).at (w/128) = root w := by
    change 10976344567366118397+11673330234144325632*90+1494186269970473680896*(w/128) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨90,7⟩).at (w/128)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨90,7⟩ (by decide +kernel) (w/128) G
  rw [E] at p
  exact p
theorem cover_26_6 (w : Nat) (h : w%64=26) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%128=26
  · exact cover_26_7 w hc get
  · have hr : w%128=90 := by omega
    exact cover_90_7 w hr get
theorem cover_58_6 (w : Nat) (h : w%64=58) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨58,6⟩).at (w/64) = root w := by
    change 10976344567366118397+11673330234144325632*58+747093134985236840448*(w/64) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨58,6⟩).at (w/64)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨58,6⟩ (by decide +kernel) (w/64) G
  rw [E] at p
  exact p
theorem cover_26_5 (w : Nat) (h : w%32=26) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%64=26
  · exact cover_26_6 w hc get
  · have hr : w%64=58 := by omega
    exact cover_58_6 w hr get
theorem cover_10_4 (w : Nat) (h : w%16=10) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%32=10
  · exact cover_10_5 w hc get
  · have hr : w%32=26 := by omega
    exact cover_26_5 w hr get
theorem cover_2_3 (w : Nat) (h : w%8=2) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%16=2
  · exact cover_2_4 w hc get
  · have hr : w%16=10 := by omega
    exact cover_10_4 w hr get
theorem cover_6_3 (w : Nat) (h : w%8=6) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨6,3⟩).at (w/8) = root w := by
    change 10976344567366118397+11673330234144325632*6+93386641873154605056*(w/8) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨6,3⟩).at (w/8)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨6,3⟩ (by decide +kernel) (w/8) G
  rw [E] at p
  exact p
theorem cover_2_2 (w : Nat) (h : w%4=2) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%8=2
  · exact cover_2_3 w hc get
  · have hr : w%8=6 := by omega
    exact cover_6_3 w hr get
theorem cover_0_1 (w : Nat) (h : w%2=0) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%4=0
  · exact cover_0_2 w hc get
  · have hr : w%4=2 := by omega
    exact cover_2_2 w hr get
theorem cover_1_5 (w : Nat) (h : w%32=1) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoPaletteChainBank.lift NexoPaletteChainBank.O ⟨1,5,0,18,33⟩).at (w/32) = root w := by
    change 10976344567366118397+11673330234144325632*1+373546567492618420224*(w/32) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoPaletteChainBank.lift NexoPaletteChainBank.O ⟨1,5,0,18,33⟩).at (w/32)) := by rw [E]; exact get
  have p := NexoPaletteChainBank.paid ⟨1,5,0,18,33⟩ (by decide +kernel) (w/32) G
  rw [E] at p
  exact p
theorem cover_17_6 (w : Nat) (h : w%64=17) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨17,6⟩).at (w/64) = root w := by
    change 10976344567366118397+11673330234144325632*17+747093134985236840448*(w/64) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨17,6⟩).at (w/64)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨17,6⟩ (by decide +kernel) (w/64) G
  rw [E] at p
  exact p
theorem cover_49_7 (w : Nat) (h : w%128=49) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨49,7⟩).at (w/128) = root w := by
    change 10976344567366118397+11673330234144325632*49+1494186269970473680896*(w/128) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨49,7⟩).at (w/128)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨49,7⟩ (by decide +kernel) (w/128) G
  rw [E] at p
  exact p
theorem cover_113_7 (w : Nat) (h : w%128=113) (get : Get (root w)) : Transfer (root w) := branch149_8 w h get
theorem cover_49_6 (w : Nat) (h : w%64=49) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%128=49
  · exact cover_49_7 w hc get
  · have hr : w%128=113 := by omega
    exact cover_113_7 w hr get
theorem cover_17_5 (w : Nat) (h : w%32=17) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%64=17
  · exact cover_17_6 w hc get
  · have hr : w%64=49 := by omega
    exact cover_49_6 w hr get
theorem cover_1_4 (w : Nat) (h : w%16=1) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%32=1
  · exact cover_1_5 w hc get
  · have hr : w%32=17 := by omega
    exact cover_17_5 w hr get
theorem cover_9_4 (w : Nat) (h : w%16=9) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoPaletteTripleCommonBank.O ⟨9,4,0,17,12,8,28⟩).at (w/16) = root w := by
    change 10976344567366118397+11673330234144325632*9+186773283746309210112*(w/16) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoPaletteTripleCommonBank.O ⟨9,4,0,17,12,8,28⟩).at (w/16)) := by rw [E]; exact get
  have p := NexoPaletteTripleCommonBank.paid ⟨9,4,0,17,12,8,28⟩ (by decide +kernel) (w/16) G
  rw [E] at p
  exact p
theorem cover_1_3 (w : Nat) (h : w%8=1) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%16=1
  · exact cover_1_4 w hc get
  · have hr : w%16=9 := by omega
    exact cover_9_4 w hr get
theorem cover_5_4 (w : Nat) (h : w%16=5) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨5,4⟩).at (w/16) = root w := by
    change 10976344567366118397+11673330234144325632*5+186773283746309210112*(w/16) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨5,4⟩).at (w/16)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨5,4⟩ (by decide +kernel) (w/16) G
  rw [E] at p
  exact p
theorem cover_13_7 (w : Nat) (h : w%128=13) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨13,7⟩).at (w/128) = root w := by
    change 10976344567366118397+11673330234144325632*13+1494186269970473680896*(w/128) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨13,7⟩).at (w/128)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨13,7⟩ (by decide +kernel) (w/128) G
  rw [E] at p
  exact p
theorem cover_77_7 (w : Nat) (h : w%128=77) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoPaletteChainBank.lift NexoPaletteChainBank.O ⟨77,7,0,20,35⟩).at (w/128) = root w := by
    change 10976344567366118397+11673330234144325632*77+1494186269970473680896*(w/128) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoPaletteChainBank.lift NexoPaletteChainBank.O ⟨77,7,0,20,35⟩).at (w/128)) := by rw [E]; exact get
  have p := NexoPaletteChainBank.paid ⟨77,7,0,20,35⟩ (by decide +kernel) (w/128) G
  rw [E] at p
  exact p
theorem cover_13_6 (w : Nat) (h : w%64=13) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%128=13
  · exact cover_13_7 w hc get
  · have hr : w%128=77 := by omega
    exact cover_77_7 w hr get
theorem cover_45_6 (w : Nat) (h : w%64=45) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨45,6⟩).at (w/64) = root w := by
    change 10976344567366118397+11673330234144325632*45+747093134985236840448*(w/64) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨45,6⟩).at (w/64)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨45,6⟩ (by decide +kernel) (w/64) G
  rw [E] at p
  exact p
theorem cover_13_5 (w : Nat) (h : w%32=13) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%64=13
  · exact cover_13_6 w hc get
  · have hr : w%64=45 := by omega
    exact cover_45_6 w hr get
theorem cover_29_5 (w : Nat) (h : w%32=29) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoPaletteTripleCommonBank.O ⟨29,5,0,18,13,8,28⟩).at (w/32) = root w := by
    change 10976344567366118397+11673330234144325632*29+373546567492618420224*(w/32) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoPaletteTripleCommonBank.O ⟨29,5,0,18,13,8,28⟩).at (w/32)) := by rw [E]; exact get
  have p := NexoPaletteTripleCommonBank.paid ⟨29,5,0,18,13,8,28⟩ (by decide +kernel) (w/32) G
  rw [E] at p
  exact p
theorem cover_13_4 (w : Nat) (h : w%16=13) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%32=13
  · exact cover_13_5 w hc get
  · have hr : w%32=29 := by omega
    exact cover_29_5 w hr get
theorem cover_5_3 (w : Nat) (h : w%8=5) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%16=5
  · exact cover_5_4 w hc get
  · have hr : w%16=13 := by omega
    exact cover_13_4 w hr get
theorem cover_1_2 (w : Nat) (h : w%4=1) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%8=1
  · exact cover_1_3 w hc get
  · have hr : w%8=5 := by omega
    exact cover_5_3 w hr get
theorem cover_3_2 (w : Nat) (h : w%4=3) (get : Get (root w)) : Transfer (root w) := by
  have E : (NexoUniformIx2Bridge.O ⟨3,2⟩).at (w/4) = root w := by
    change 10976344567366118397+11673330234144325632*3+46693320936577302528*(w/4) = 10976344567366118397+11673330234144325632*w
    omega
  have G : Get ((NexoUniformIx2Bridge.O ⟨3,2⟩).at (w/4)) := by rw [E]; exact get
  have p := NexoUniformIx2Bridge.paid ⟨3,2⟩ (by decide +kernel) (w/4) G
  rw [E] at p
  exact p
theorem cover_1_1 (w : Nat) (h : w%2=1) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%4=1
  · exact cover_1_2 w hc get
  · have hr : w%4=3 := by omega
    exact cover_3_2 w hr get
theorem cover_0_0 (w : Nat) (h : w%1=0) (get : Get (root w)) : Transfer (root w) := by
  by_cases hc : w%2=0
  · exact cover_0_1 w hc get
  · have hr : w%2=1 := by omega
    exact cover_1_1 w hr get
theorem whole (w : Nat) (get : Get (root w)) : Transfer (root w) :=
  cover_0_0 w (by omega) get
#print axioms whole
end NexoWholeOddRest28
