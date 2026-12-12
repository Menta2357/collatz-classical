import Q81R5Partition123
namespace CollatzCharacterBridge.Q81R5Cofactor5
open StagedCylinder Q81R5Historical A2SecondSwitchWordCompiler A2CertifiedLanding
def k (s : Nat) := 3207169+2^24*s
def A (s : Nat) := 83976174852608019889256239786548702419834446745459+439292790065814774945191904165109864670942516477952*s
def V (s : Nat) := 125964262278912029833884359679823053629751670118189+658939185098722162417787856247664797006413774716928*s
def U (s : Nat) := 47236598354592011187706634879933645111156876294321+247102194412020810906670446092874298877405165518848*s
def R (s : Nat) := 35427448765944008390779976159950233833367657220741+185326645809015608180002834569655724158053874139136*s
def B (s : Nat) := 7093490336711384248410260729535933965476232880413+37107181492704815834625201343124731634551741584072*s
def m (s : Nat) := 1773372584177846062102565182383983491369058220103+9276795373176203958656300335781182908637935396018*s
theorem guard (s : Nat) : R s%262144=232069 ∧ 128*R s=81*Y (k s)+89 := by unfold R Y k; omega
theorem bounds (s : Nat) : 0<m s ∧ m s<N (k s) := by unfold m N k; omega
theorem outside123 (s : Nat) : ¬ Q81R5Partition123.Covered123 (k s) := by unfold Q81R5Partition123.Covered123 k; omega
private theorem fixed (word : List Nat) {x y : Nat}
    (xp : 0<x) (xo : x%2=1) (yp : 0<y) (yo : y%2=1)
    (valid : ValWord word) (book : 2^total word*y=3^word.length*x+cost word) :
    Segment x y word.length (total word) (cost word) :=
  compile_word word xp xo yp yo valid book
theorem first (s : Nat) : Segment (Y (k s)) (A s) 1 1 1 := by
  exact fixed [1] (by simp only [Y, k, A]; omega) (by simp only [Y, k, A]; omega)
    (by simp only [Y, k, A]; omega) (by simp only [Y, k, A]; omega) (by simp [ValWord])
    (by change 2^1*(A s)=3^1*(Y (k s))+1; unfold Y k A; omega)
theorem second (s : Nat) : Segment (A s) (V s) 1 1 1 := by
  exact fixed [1] (by simp only [A, V]; omega) (by simp only [A, V]; omega)
    (by simp only [A, V]; omega) (by simp only [A, V]; omega) (by simp [ValWord])
    (by change 2^1*(V s)=3^1*(A s)+1; unfold A V; omega)
theorem third (s : Nat) : Segment (V s) (U s) 1 3 1 := by
  exact fixed [3] (by simp only [V, U]; omega) (by simp only [V, U]; omega)
    (by simp only [V, U]; omega) (by simp only [V, U]; omega) (by simp [ValWord])
    (by change 2^3*(U s)=3^1*(V s)+1; unfold V U; omega)
theorem tail (s : Nat) : Segment (Y (k s)) (B s) 12 22 12293753 := by
  exact fixed [1,1,3,2,4,2,1,2,1,2,2,1] (by simp only [Y, k, B]; omega) (by simp only [Y, k, B]; omega)
    (by simp only [Y, k, B]; omega) (by simp only [Y, k, B]; omega) (by simp [ValWord])
    (by change 2^22*(B s)=3^12*(Y (k s))+12293753; unfold Y k B; omega)
theorem pending (s : Nat) : Q81R5Partition123.PendingLow (k s) := by
  have whole := compose (compose (compose (history (k s)).2 (first s)) (second s)) (third s)
  exact ⟨Q81R5Partition.PendingLow.afterOne (b := 1) (c := 3) (by decide)
    (first s) (second s) (third s) whole,outside123 s⟩

theorem meeting (s : Nat) : ∃ z a, 1≤a ∧
    Segment (N (k s)) z 103 (162+a) 138933564030613911939169968027626038399231401971083 ∧
    Segment (m s) z 1 a 1 ∧ 0<z ∧ z%2=1 := by
  have mo : m s%2=1 := by unfold m; omega
  obtain ⟨a,ha,small⟩ := Q81HighConsumers.physical_next (m s) (bounds s).1 mo
  have ep := A2Header.physical_endpoint small.physical
  have zp : 0<step (m s) := step_pos _
  have zo : step (m s)%2=1 := step_odd _
  have eq : 3*B s+1=4*(3*m s+1) := by unfold B m; omega
  have book : 2^(a+2)*step (m s)=3*B s+1 := by
    rw [eq,Nat.pow_add]
    have sb : 2^a*step (m s)=3*m s+1 := by simpa [orbit, Nat.pow_one] using small.book
    rw [Nat.mul_comm (2^a) (2^2),Nat.mul_assoc,sb]
  have edge : Segment (B s) (step (m s)) 1 (a+2) 1 :=
    fixed [a+2] (by simp only [B]; omega) (by simp only [B]; omega) zp zo
      (by simp [ValWord]) (by simpa using book)
  refine ⟨_,a,ha,?_,?_,zp,zo⟩
  · have costEq : 3*(531441*costY+4283747706041741309970690017523837690769238392832)+1461501637330902918203684832716283019655932542976 = 138933564030613911939169968027626038399231401971083 := by decide
    simpa only [Nat.reduceAdd, Nat.add_assoc,Nat.add_comm a 2,← Nat.add_assoc 160 2 a,Nat.reducePow,Nat.reduceMul,Nat.mul_one,costEq] using
      compose (compose (history (k s)).2 (tail s)) edge
  · simpa [orbit] using small

theorem paid (s : Nat) : PaidMeeting (N (k s)) := by
  obtain ⟨z,a,_,big,small,zp,zo⟩ := meeting s
  exact ⟨m s,z,103,162+a,_,1,a,1,(bounds s).1,by unfold m; omega,(bounds s).2,zp,zo,big,small⟩
end CollatzCharacterBridge.Q81R5Cofactor5

