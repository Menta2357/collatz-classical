import Min177
namespace Min229
open Component159 Min176 Min177
theorem mixed (v x : Nat) (r : v%9=4) (hx : 160000≤x)
 (lo : 9472*x<10000*v) (hi : 10000*v<9473*x) :
 ∃ u, 0<u ∧ 8419*x<10000*u ∧ 10000*u<8421*x ∧ walk u 3=v ∧ odds u 3=2 := by
 let a:=v/9
 have h : v=9*a+4 := by unfold a;omega
 let u:=8*a+3
 have e : walk u 1=12*a+5 := by rw [last];simp only [walk,T,u];split <;> omega
 have f : walk u 2=18*a+8 := by rw [last,e];unfold T;split <;> omega
 have g : walk u 3=v := by rw [last,f];unfold T;split <;> omega
 refine ⟨u,by unfold u;omega,by unfold u;omega,by unfold u;omega,g,?_⟩
 simp only [odds,e,f,show walk u 0=u from rfl];unfold u;omega
end Min229
