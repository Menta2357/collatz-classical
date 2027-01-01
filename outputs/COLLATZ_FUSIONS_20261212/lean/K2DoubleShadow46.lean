import Base0Early620
namespace K2DoubleShadow46
open CollatzCharacterBridge CoberturaV4Kernel TerrasClock Base0Variable620

def t (u : Nat) := 29+64*u
def x (u : Nat) := 4739954134+10460353203*u
def m (u : Nat) := 404476086080+892616806656*u
def y (u : Nat) := 448910985404+990677827584*u
def g (r q : Nat) := 3^(r-2)*q
def z (b : Nat) := if (b+1)%256=185 then b/4 else (3*b+2)/4
def finish (r q : Nat) := (27*z (g r q-1)+38)/64

theorem labels (u : Nat) : m u<y u ∧ y u-m u=44434899324+98061020928*u ∧
    m u%27=20 ∧ y u%27=20 ∧ ((m u-20)/27+2)%4=2 := by unfold m y; omega

theorem prefixM (u : Nat) : Path (m u) 8 (x u) 1 64 "EEEEEEOE" := by
  have p : Path 404476086080 8 4739954134 1 64 "EEEEEEOE" := by unfold Path; decide +kernel
  rw [show m u=404476086080+2^8*(3486784401*u) by unfold m; omega,
      show x u=4739954134+3^1*(3486784401*u) by unfold x; omega]
  exact liftPath p _

theorem prefixY (u : Nat) : Path (y u) 24 (27*x u-5) 14 47024932 "EEOOOOEOEOOOEOOEEOEOEOOE" := by
  have p : Path 448910985404 24 127978761613 14 47024932 "EEOOOOEOEOOOEOOEEOEOEOOE" := by unfold Path; decide +kernel
  rw [show y u=448910985404+2^24*(59049*u) by unfold y; omega,
      show 27*x u-5=127978761613+3^14*(59049*u) by unfold x; omega]
  exact liftPath p _

theorem runs (u r q : Nat) (hr : 6≤r) (he : x u+1=2^r*q) :
    orbit (x u) r+1=9*g r q ∧ orbit (27*x u-5) r+1=g r q := by
  let k := r-5
  have ek : r=k+5 := by dsimp [k]; omega
  let v := 2^k*q
  have ex : x u+1=32*v := by rw [he,ek,Nat.pow_add]; dsimp [v]; change 2^k*32*q=_; ac_rfl
  have eg : g r q=3^k*(27*q) := by unfold g; rw [show r-2=k+3 by omega,Nat.pow_add,Nat.mul_assoc]
  have a := (run he).1
  have f : 27*x u-5=0+2^5*(27*v-1) := by omega
  have p := (liftPath (show Path 0 5 0 0 0 "EEEEE" by unfold Path; decide) (27*v-1)).1
  rw [← f] at p
  have b : orbit (27*x u-5) 5+1=2^k*(27*q) := by
    rw [show 2^k*(27*q)=27*v by dsimp [v]; ac_rfl]; omega
  constructor
  · rw [a,eg,ek,Nat.pow_add]; change 3^k*243*q=9*(3^k*(27*q))
    rw [show 243=9*27 by decide]; ac_rfl
  · rw [eg,show r=5+k by omega,orbit_add,(run b).1]

theorem phase (v : Nat) (guard : v%256=185 ∨ v%256=147) :
    orbit (9*v-1) 2=9*z (v-1)+2 ∧ orbit (v-1) 2=z (v-1) ∧ z (v-1)%64=46 := by
  let j := v/256
  rcases guard with h|h
  · have eq : v=185+256*j := by dsimp [j]; omega
    have hz : z (v-1)=46+64*j := by unfold z; split <;> omega
    rw [hz,eq]
    rw [show 9*(185+256*j)-1=1664+2^2*(576*j) by omega,(CoberturaInverted.cylinder 1664 2 _).1]
    rw [show (185+256*j)-1=184+2^2*(64*j) by omega,(CoberturaInverted.cylinder 184 2 _).1]
    change 416+1*(576*j)=_ ∧ 46+1*(64*j)=_ ∧ _; omega
  · have eq : v=147+256*j := by dsimp [j]; omega
    have hz : z (v-1)=110+192*j := by unfold z; split <;> omega
    rw [hz,eq]
    rw [show 9*(147+256*j)-1=1322+2^2*(576*j) by omega,(CoberturaInverted.cylinder 1322 2 _).1]
    rw [show (147+256*j)-1=146+2^2*(64*j) by omega,(CoberturaInverted.cylinder 146 2 _).1]
    change 992+3*(576*j)=_ ∧ 110+3*(64*j)=_ ∧ _; omega

theorem historical (u r q : Nat) (hr : 6≤r) (he : x u+1=2^r*q) (_odd : q%2=1)
    (guard : g r q%256=185 ∨ g r q%256=147) :
    orbit (m u) (r+16)=finish r q ∧ orbit (y u) (r+32)=finish r q := by
  obtain ⟨a,b⟩ := runs u r q hr he
  obtain ⟨l,k,mod⟩ := phase _ guard
  let Z := z (g r q-1)
  have ez : Z=46+64*(Z/64) := by dsimp [Z]; omega
  obtain ⟨f,p⟩ := Base0Early620.row46 (Z/64)
  have one : orbit (9*Z+2) 6=finish r q := by
    have e := p.1
    rw [← ez] at e
    rw [e]; change _=(27*Z+38)/64; omega
  have two : orbit Z 6=finish r q := by
    have e := f.1
    rw [← ez] at e
    rw [e]; change _=(27*Z+38)/64; omega
  constructor
  · rw [show r+16=((8+r)+2)+6 by omega,orbit_add,orbit_add,orbit_add,(prefixM u).1,
        show orbit (x u) r=9*g r q-1 by omega,l]; exact one
  · rw [show r+32=((24+r)+2)+6 by omega,orbit_add,orbit_add,orbit_add,(prefixY u).1,
        show orbit (27*x u-5) r=g r q-1 by omega,k]; exact two

theorem convergence (u r q : Nat) (hr : 6≤r) (he : x u+1=2^r*q) (odd : q%2=1)
    (guard : g r q%256=185 ∨ g r q%256=147) (hm : C (m u)) : C (y u) := by
  obtain ⟨l,k⟩ := historical u r q hr he odd guard
  have c := (CoberturaInverted.converges_shift _ (r+16)).mpr hm
  rw [l,← k] at c
  exact (CoberturaInverted.converges_shift _ (r+32)).mp c

theorem sample185 : t 64908723=4154158301 ∧ x 64908723+1=2^18*2590058034041 ∧ 2590058034041%2=1 ∧
    g 18 2590058034041%256=185 ∧ orbit (m 64908723) 34=11759080665076674212 ∧ orbit (y 64908723) 50=11759080665076674212 := by decide +kernel

theorem sample147 : t 14052787=899378397 ∧ x 14052787+1=2^18*560749512659 ∧ 560749512659%2=1 ∧
    g 18 560749512659%256=147 ∧ orbit (m 14052787) 34=7637549428155286064 ∧ orbit (y 14052787) 50=7637549428155286064 := by decide +kernel
end K2DoubleShadow46
