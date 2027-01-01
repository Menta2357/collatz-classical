import NexoFold79
import NexoJump65
import K2Admit81
namespace NexoBridge82
open CentralBridge (LiveNow)
open P53Balance (newRank)
open CollatzCharacterBridge.CoberturaInverted NexoMatch42 NexoBase43
open K2Origin112 NexoRest51 K2Period
open TerrasClock (orbit oddCount)
open NexoJump65 (ax ay bx by0)
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 65536
def eqb (a b c d s t : Nat) := decide (
  a=2^s*(a/2^s) ∧ c=2^t*(c/2^t) ∧ orbit b s=orbit d t ∧
  3^(oddCount b s)*(a/2^s)=3^(oddCount d t)*(c/2^t))
theorem meet (a b c d s t q : Nat) (h : eqb a b c d s t = true) :
    Converges (b+a*q) ↔ Converges (d+c*q) := by
  unfold eqb at h
  obtain ⟨ha,hc,e,w⟩ := of_decide_eq_true h
  have E : orbit (b+a*q) s = orbit (d+c*q) t := by
    rw [ha,hc,Nat.mul_assoc (2^s),Nat.mul_assoc (2^t),
      (R370Cut149.liftOrbit s _ _).2,(R370Cut149.liftOrbit t _ _).2,e,
      ← Nat.mul_assoc,← Nat.mul_assoc,w]
  have hh := converges_shift (b+a*q) s
  rw [E] at hh
  exact hh.symm.trans (converges_shift (d+c*q) t)
def A := NexoMatch42.C*2^64
def B := NexoMatch42.C*14554241653716343095+NexoMatch42.D
def ok (n r x y a b c d s t l h g u : Nat) := decide ((n,r,x,y) ∈ K2Admit81.rows ∧
  a%Q=0 ∧ b%Q=x ∧ 9*a*2^(99+529)<A ∧ (9*(b+1)*2^529+7)*2^99<B ∧
  c%Q=0 ∧ d%Q=y ∧ 9*c*2^(99+529)<A ∧ (9*(d+1)*2^529+7)*2^99<B ∧
  eqb (ax n) (bx n) (3*a) (X b) s t=true ∧ eqb (27*a) (Y b) (3*c) (X d) l h=true ∧
  eqb (ay n) (by0 n) (27*c) (Y d) u g=true)
def Paid (n : Nat) := ∀ i z, Outside → Root i z → Below Corridor i → Transfer (label v n z)
theorem give (n r x y a b c d s t l h g u : Nat) (good : ok n r x y a b c d s t l h g u=true) : Paid n := by
  unfold ok at good
  obtain ⟨mem,ha,hb,lo1,hi1,hc,hd,lo,hi,ex,em,ey⟩ := of_decide_eq_true good
  intro i z rem root ih
  let q := quotient z
  have E : (9*i+7)*2^99=A*q+B := by
    have H : (9*i+7)*2^99=NexoMatch42.C*v z+NexoMatch42.D := by
      unfold Root at root
      rw [root,←Nat.pow_add,←NexoBase43.base]
      congr 1
      unfold K2Period.exp
      have hb : m0≥5335 := by decide +kernel
      omega
    rw [H]
    unfold v A B q
    ring
  have lt := NexoPrice52.alg i c d q A B E lo hi
  have lt1 := NexoPrice52.alg i a b q A B E lo1 hi1
  have e : (a*q+b)%Q=x := by rw [Nat.add_mod,Nat.mul_mod,ha,Nat.zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod,hb]
  have f : (c*q+d)%Q=y := by rw [Nat.add_mod,Nat.mul_mod,hc,Nat.zero_mul,Nat.zero_mod,zero_add,Nat.mod_mod,hd]
  obtain ⟨⟨liv1,off1⟩,live,off⟩ := K2Admit81.admitRows n r x y mem _ _ e f
  have pay1 : Transfer (a*q+b) := by
    apply K2Band.cone Corridor phase (extra rem) i ih _ liv1 off1
    unfold P53Balance.NewDown at lt1
    omega
  have mm := meet _ _ _ _ _ _ q em
  rw [show Y b + 27*a*q = Y (a*q+b) by unfold Y;ring,
      show X d + 3*c*q = X (c*q+d) by unfold X;ring] at mm
  have pay : Transfer (c*q+d) := by
    apply K2Band.cone Corridor phase (extra rem) i ih _ live off
    unfold P53Balance.NewDown at lt
    omega
  have xx := meet _ _ _ _ _ _ q ex
  have yy := meet _ _ _ _ _ _ q ey
  rw [show bx n + ax n*q = X (label v n z) by unfold bx ax label v q X; ring,
      show X b + 3*a*q = X (a*q+b) by unfold X;ring] at xx
  rw [show by0 n + ay n*q = Y (label v n z) by unfold by0 ay label v q Y; ring,
      show Y d + 27*c*q = Y (c*q+d) by unfold Y;ring] at yy
  exact fun hx => yy.mpr (pay (mm.mp (pay1 (xx.mp hx))))
theorem paid824 : Paid 824 := give 824 0 169166849173442509011 389405959602628655443 20338776387174896418354694634954967978810905639082949057769731764221892150898655529108204538019334589371623669248338799330869126465853714591358420326929498237832904939911886538977059002462630338402547686453646194152861262772368472757939758142680126583080223891983046326169345046492319906553764053801779206840484105911523165767892827602926470344512670463628105012089353815374980028444275392093080401303108146097984902811856804777255771342036031751400863139941586282087540782861397160373734916833491109854432386949298646246582786162844090636007636992 16047030592337804695939209281209598782567738699643143265049808645444791185392412728796532353358770232154253929475186216695586292921702854917280006371535163085988617318797110841320468040105669003555870864419805703822837739350197750385012309046156653733857991143241561657400861548951970762187322148365603344409351601054778395114250947050852272871376436814983078266820501465928993149401508623741059432835554731351438127579821650136367880899202040068925862948697887782257278969545544248619049377448520367988686193219006444948720579151567685518918400211 1906760286297646539220752622027028248013522403664026474165912352895802389146748955853894175439312617753589718992031762437268980606173785742939851905649640459796834838116739363029099281480871594225238845605029330701830743384909544321056852325876261867163770989873410593078376098108654991239415380043916800641295384929205296790739952587774356594798062855965134844883376920191404377666650818008726287622166388696686084638611575447867728563315877976693830919369523713945706948393255983785037648453139791548853036276496748085617136202766633497125715968 1504409118031669190244300870113399885865725503091544681098419560510449173630538693324674908127384709264461305888298707815211214961409642648495000597331421539311432873637229141373793878759906469083362893539356784733391038064081039098594903973077186287549186669678896405381330770214247258955061451409275313538376712598885474541961026286017400581691540951404663587514422012430843107756391433475724321828333256064197324460608279700284488834300191256461799651440426979586619903394894773308035879135798784498939330614281854213942554295459470517398600019 0 17 7 2 12 0 (by decide +kernel)

def ExternalJ := ∀ i z, CentralBridge.LiveNow i → Root i z → Transfer (NexoCorridor50.J z)
theorem step (rem : Outside) (i z : Nat) (r : Root i z) (ih : Below Corridor i)
    (j : Transfer (NexoCorridor50.J z)) : Transfer i := by
  apply NexoFold79.step rem i z r ih
  refine ⟨j,?_⟩
  intro n hn
  simp only [NexoFold79.rows,List.mem_singleton] at hn
  subst n
  exact paid824 i z rem r ih
theorem restore (pay : ExternalJ) (rem : Outside) : K2Golden149.Remaining := by
  have aux : ∀ b i, LiveNow i → Corridor i → newRank i < b → Transfer i := by
    intro b
    induction b with
    | zero => intro i _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ b ih =>
      intro i li ci hi
      obtain ⟨z,h⟩ := ci
      apply step rem i z h _ (pay i z li h)
      intro j lj cj lt
      exact ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
  intro i li old
  by_cases ci : Corridor i
  · exact aux (newRank i+1) i li ci (Nat.lt_succ_self _)
  · exact rem i li (fun bad => bad.elim old ci)
theorem remaining_iff (pay : ExternalJ) : K2Golden149.Remaining ↔ Outside :=
  ⟨fun old i li off => old i li (fun u => off (.inl u)),restore pay⟩
end NexoBridge82
