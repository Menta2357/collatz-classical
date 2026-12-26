import SignaturePort
import QCylinder
namespace ShadowDirect
open TerrasClock VecinosResiduals GapSkewFast103 Frontier2047HostPartition
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted
open Rest28Shadow34 (a ad m)
open Rest28Triple (Get)
open QAutomaton (Tracks run hit)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def start : QAutomaton.State := ⟨1,-2⟩
def Accept (bs : List Bool) := run start bs=hit
def Path (bs : List Bool) (x : Nat) := Tracks start x (3*x-2) bs
def Direct (w : Nat) := ∃ H B : Nat, m w=1+4^H*B ∧
  ∃ bs, Accept bs ∧ Path bs (1+3^H*B)
def Extra (w : Nat) := Direct w ∧ ¬Rest28Shadow34.Guard w

theorem terminal {bs : List Bool} {x : Nat} (hx : 0<x) (ok : Accept bs) (path : Path bs x) :
    Converges x ↔ Converges (3*x-2) := by
  have rel : QAutomaton.Rel start x (3*x-2) := by
    change ((3*x-2:Nat):Int)=3*(x:Int)+(-2)
    omega
  have eq := QAutomaton.meet rel path ok
  exact (converges_shift x bs.length).symm.trans
    ((iff_of_eq (congrArg Converges eq)).trans (converges_shift (3*x-2) bs.length))

theorem transfer {w : Nat} (h : Direct w) (get : Get (a+ad*w)) : Transfer (a+ad*w) := by
  obtain ⟨H,B,e,bs,ok,path⟩ := h
  apply Rest28Triple.route w _ get
  rw [e,show 3*(1+4^H*B)-2=1+3*(4^H*B) by omega]
  apply Rest28Triple.normalize
  have g := terminal (by omega) ok path
  exact g.mp

theorem line (bs : List Bool) :
    ∃ r : Nat, r<2^bs.length ∧ ∀ t, Path bs (1+9*t) ↔ ∃ z, t=r+2^bs.length*z := by
  obtain ⟨r,hr,c⟩ := QAutomaton.cylinder bs start 1 9 1 27 (by decide) (by decide)
  refine ⟨r,hr,?_⟩
  intro t
  unfold Path
  rw [show 3*(1+9*t)-2=1+27*t by omega]
  exact c t

theorem allWords (H : Nat) {bs : List Bool} (ok : Accept bs) :
    ∃ w₀ : Nat, ∀ u : Nat, let w := w₀+4^H*2^bs.length*u;
      (∃ B, m w=1+4^H*B ∧ Path bs (1+3^H*B)) ∧ Direct w ∧ LiveNow (a+ad*w) ∧
      ¬K17FirstTwo.Candidate (a+ad*w) ∧ (Get (a+ad*w) → Transfer (a+ad*w)) := by
  obtain ⟨r,_,path⟩ := line bs
  obtain ⟨w₀,t,L,_,p⟩ := ShadowSignature.baseLine H r bs.length
  refine ⟨w₀,?_⟩
  intro u
  obtain ⟨B,e,eq⟩ := p u
  have track : Path bs (1+3^H*B) := by
    rw [eq]
    unfold ShadowSignature.y
    rw [show 1+9*r+2^bs.length*(9*(t+L*u))=1+9*(r+2^bs.length*(t+L*u)) by
      rw [show 2^bs.length*(9*(t+L*u))=9*(2^bs.length*(t+L*u)) by ac_rfl];omega]
    exact (path _).mpr ⟨_,rfl⟩
  have g : Direct (w₀+4^H*2^bs.length*u) := ⟨H,B,e,bs,ok,track⟩
  have f := Rest28Mixed.fresh (w₀+4^H*2^bs.length*u)
  exact ⟨⟨B,e,track⟩,g,f.1,f.2,transfer g⟩

theorem short (u : Nat) : orbit (6+32*u) 5=2+9*u ∧ orbit (3*(6+32*u)-2) 5=2+9*u := by
  rw [show 3*(6+32*u)-2=16+2^5*(3*u) by omega]
  rw [show (32:Nat)=2^5 by decide]
  rw [ShadowSignature.affine,ShadowSignature.affine,
      show orbit 6 5=2 by decide +kernel,show orbit 16 5=2 by decide +kernel,
      show ShadowSignature.odds 6 5=2 by decide +kernel,
      show ShadowSignature.odds 16 5=1 by decide +kernel]
  constructor <;> omega

def word : List Bool := [false,true,true,false,true]

theorem accepted : Accept word := by unfold Accept; decide +kernel

theorem tracksShort (u : Nat) : Path word (6+32*u) := by
  have h : Path word 6 := by
    unfold Path word
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_pos (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    refine ⟨by decide +kernel,?_⟩
    rw [Tracks,if_neg (by decide +kernel)]
    exact ⟨by decide +kernel,True.intro⟩
  obtain ⟨r,_,c⟩ := QAutomaton.cylinder word start 6 1 16 3 (by decide) (by decide)
  obtain ⟨v,hv⟩ := (c 0).mp h
  have hr : r=0 := by omega
  have hh := (c (32*u)).mpr ⟨u,by rw [hr,Nat.zero_add]; rfl⟩
  unfold Path
  rw [show 3*(6+32*u)-2=16+3*(32*u) by omega]
  simpa only [Nat.one_mul] using hh

-- The old direct Minus branch is sufficient, independently of AdjGuard.
theorem oldTerminal (u : Nat) : Offset2Expanded.Terminal (6+32*u) := by
  have term : ReverseQ64.Terminal (2+16*u) := by
    unfold ReverseQ64.Terminal
    omega
  have g : ForwardQ64.MinusGuard (3+16*u) :=
    ⟨0,2+16*u,by simp only [Nat.pow_zero,Nat.one_mul];omega,by simpa only [Nat.pow_zero,Nat.one_mul] using term⟩
  have lift : Lift37Q64.Guard (3+16*u) :=
    ⟨0,2+16*u,by simp only [Nat.pow_zero,Nat.one_mul];omega,Or.inl (Or.inl (by rw [show 1+3^0*(2+16*u)=3+16*u by omega];exact g))⟩
  exact Or.inl ⟨3+16*u,by omega,lift⟩

theorem historical (u : Nat) : Offset2Expanded.Guard (6+32*u) := by
  refine ⟨0,5+32*u,by omega,?_⟩
  rw [show 1+3^0*(5+32*u)=6+32*u by omega]
  exact oldTerminal u

theorem normalizedOverlap {w H B : Nat} (e : m w=1+4^H*B)
    (h : (1+3^H*B)%32=6) : Direct w ∧ Rest28Shadow34.Guard w ∧ ¬Extra w := by
  obtain ⟨u,eu⟩ : ∃ u, 1+3^H*B=6+32*u := ⟨(1+3^H*B)/32,by omega⟩
  have old : Rest28Shadow34.Guard w := ⟨H,B,e,by rw [eu];exact oldTerminal u⟩
  exact ⟨⟨H,B,e,word,accepted,by rw [eu];exact tracksShort u⟩,old,fun g => g.2 old⟩

theorem overlap {w : Nat} (hw : m w%32=6) : Direct w ∧ Rest28Shadow34.Guard w ∧ ¬Extra w := by
  obtain ⟨u,e⟩ : ∃ u, m w=6+32*u := ⟨m w/32,by omega⟩
  have old : Rest28Shadow34.Guard w := by unfold Rest28Shadow34.Guard;rw [e];exact historical u
  have path : Path word (1+3^0*(5+32*u)) := by
    rw [show 1+3^0*(5+32*u)=6+32*u by omega]
    exact tracksShort u
  exact ⟨⟨0,5+32*u,by rw [e];omega,word,accepted,path⟩,old,fun g => g.2 old⟩

theorem control (s : Nat) : m (7+128*s)%128=70 ∧ Direct (7+128*s) ∧
    Rest28Shadow34.Guard (7+128*s) ∧ ¬Extra (7+128*s) := by
  constructor
  · unfold m;omega
  · apply overlap; unfold m;omega

theorem exact_delta (w : Nat) : (Rest28Shadow34.Guard w ∨ Direct w) ↔
    (Rest28Shadow34.Guard w ∨ Extra w) := by
  unfold Extra
  by_cases g : Rest28Shadow34.Guard w <;> simp [g]
end ShadowDirect
