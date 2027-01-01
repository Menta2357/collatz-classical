import Frontier2047Ternary
namespace PortNightFinite
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
set_option maxHeartbeats 150000000

inductive Leaf : Nat → Prop where
  | p0 (t : Nat) : Leaf (1025042357061397+1542441841901568*t)
  | p1 (t : Nat) : Leaf (9588107043173725+14427791579676672*t)
  | p2 (t : Nat) : Leaf (4794053521586917+7213895789838336*t)
  | p3 (t : Nat) : Leaf (134071312642675+192805230237696*t)
  | p4 (t : Nat) : Leaf (106958077140499+385610460475392*t)
  | p5 (t : Nat) : Leaf (4530298576723+48201307559424*t)
  | p6 (t : Nat) : Leaf (17877289710003+190210142896128*t)
  | p7 (t : Nat) (outside : t%33554432≠4061255) : Leaf (28630952356435+48201307559424*t)
  | p8 (t : Nat) : Leaf (112982361158067+190210142896128*t)
  | p9 (t : Nat) : Leaf (30969500443397013193+255872592269367312384*t)
  | p10 (t : Nat) : Leaf (9798943499668586203+80959687397729501184*t)
  | p11 (t : Nat) : Leaf (53766493825342035+444223250467651584*t)
  | p12 (t : Nat) : Leaf (1451695333284234993+11994027762626592768*t)
  | p13 (t : Nat) : Leaf (772492006869975478707+6382393305518410039296*t)
  | p14 (t : Nat) : Leaf (16580625466579+24100653779712*t)
  | p15 (t : Nat) : Leaf (275720745861919+400771988324352*t)
  | p16 (t : Nat) : Leaf (217853428829191+316659348799488*t)
  | p17 (t : Nat) : Leaf (65429825434035+95105071448064*t)

theorem t167 (paid : ∀ i, Leaf i → Transfer i) (t : Nat) : Transfer (97079583812135079+146081389744226304*t) := by
  have p1 := paid _ (Leaf.p0 t)
  have p2 := paid _ (Leaf.p1 t)
  have p3 := paid _ (Leaf.p2 t)
  have e0 := shift_meet (xp ⟨97079583812135079,146081389744226304⟩) 38
    (xp ⟨1025042357061397,1542441841901568⟩) 14 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨1025042357061397,1542441841901568⟩) 14
    (xp ⟨9588107043173725,14427791579676672⟩) 41 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨9588107043173725,14427791579676672⟩) 28
    (xp ⟨4794053521586917,7213895789838336⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨4794053521586917,7213895789838336⟩) 40
    (yp ⟨97079583812135079,146081389744226304⟩) 38 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (p3 (e2 (p2 (e1 (p1 (e0 (hx)))))))

theorem tgap8 (paid : ∀ i, Leaf i → Transfer i) (t : Nat) : Transfer (15854109788040189+22799473113563136*t) := by
  have p1 := paid _ (Leaf.p3 t)
  have e0 := shift_meet (xp ⟨15854109788040189,22799473113563136⟩) 41
    (xp ⟨134071312642675,192805230237696⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨134071312642675,192805230237696⟩) 11
    (yp ⟨15854109788040189,22799473113563136⟩) 48 (by decide +kernel) t
  rw [yp_at,yp_at] at e1
  exact fun hx => e1 (p1 (e0 (hx)))

theorem tgap7 (paid : ∀ i, Leaf i → Transfer i) (t : Nat) : Transfer (12647933881445373+45598946227126272*t) := by
  have p1 := paid _ (Leaf.p4 t)
  have e0 := shift_meet (xp ⟨12647933881445373,45598946227126272⟩) 41
    (xp ⟨106958077140499,385610460475392⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨106958077140499,385610460475392⟩) 12
    (yp ⟨12647933881445373,45598946227126272⟩) 49 (by decide +kernel) t
  rw [yp_at,yp_at] at e1
  exact fun hx => e1 (p1 (e0 (hx)))

theorem tminus (paid : ∀ i, Leaf i → Transfer i) (t : Nat) : Transfer (535713789864957+5699868278390784*t) := by
  have p1 := paid _ (Leaf.p5 t)
  have p2 := paid _ (Leaf.p6 t)
  have e0 := shift_meet (xp ⟨535713789864957,5699868278390784⟩) 41
    (xp ⟨4530298576723,48201307559424⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨4530298576723,48201307559424⟩) 8
    (xp ⟨17877289710003,190210142896128⟩) 29 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨17877289710003,190210142896128⟩) 19
    (yp ⟨535713789864957,5699868278390784⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (p2 (e1 (p1 (e0 (hx)))))

theorem t19 (paid : ∀ i, Leaf i → Transfer i) (t : Nat) (outside : t%33554432≠4061255) : Transfer (3385647929060349+5699868278390784*t) := by
  have p1 := paid _ (Leaf.p7 t outside)
  have p2 := paid _ (Leaf.p8 t)
  have e0 := shift_meet (xp ⟨3385647929060349,5699868278390784⟩) 41
    (xp ⟨28630952356435,48201307559424⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨28630952356435,48201307559424⟩) 8
    (xp ⟨112982361158067,190210142896128⟩) 29 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨112982361158067,190210142896128⟩) 19
    (yp ⟨3385647929060349,5699868278390784⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e2
  exact fun hx => e2 (p2 (e1 (p1 (e0 (hx)))))

theorem ttail (paid : ∀ i, Leaf i → Transfer i) (t : Nat) : Transfer (23148621930603892534269+191255842556220631154688*t) := by
  have p1 := paid _ (Leaf.p9 t)
  have p2 := paid _ (Leaf.p10 t)
  have p3 := paid _ (Leaf.p11 t)
  have p4 := paid _ (Leaf.p12 t)
  have p5 := paid _ (Leaf.p13 t)
  have e0 := shift_meet (xp ⟨23148621930603892534269,191255842556220631154688⟩) 59
    (xp ⟨30969500443397013193,255872592269367312384⟩) 13 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨30969500443397013193,255872592269367312384⟩) 25
    (xp ⟨9798943499668586203,80959687397729501184⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨9798943499668586203,80959687397729501184⟩) 17
    (xp ⟨53766493825342035,444223250467651584⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨53766493825342035,444223250467651584⟩) 10
    (xp ⟨1451695333284234993,11994027762626592768⟩) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨1451695333284234993,11994027762626592768⟩) 0
    (xp ⟨772492006869975478707,6382393305518410039296⟩) 36 (by decide +kernel) t
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨772492006869975478707,6382393305518410039296⟩) 19
    (yp ⟨23148621930603892534269,191255842556220631154688⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e5
  exact fun hx => e5 (p5 (e4 (p4 (e3 (p3 (e2 (p2 (e1 (p1 (e0 (hx)))))))))))

theorem t11 (paid : ∀ i, Leaf i → Transfer i) (t : Nat) : Transfer (1960680859462653+2849934139195392*t) := by
  have p1 := paid _ (Leaf.p14 t)
  have p2 := paid _ (Leaf.p15 t)
  have p3 := paid _ (Leaf.p16 t)
  have p4 := paid _ (Leaf.p17 t)
  have e0 := shift_meet (xp ⟨1960680859462653,2849934139195392⟩) 41
    (xp ⟨16580625466579,24100653779712⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨16580625466579,24100653779712⟩) 7
    (xp ⟨275720745861919,400771988324352⟩) 38 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨275720745861919,400771988324352⟩) 22
    (xp ⟨217853428829191,316659348799488⟩) 28 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨217853428829191,316659348799488⟩) 27
    (xp ⟨65429825434035,95105071448064⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨65429825434035,95105071448064⟩) 19
    (yp ⟨1960680859462653,2849934139195392⟩) 35 (by decide +kernel) t
  rw [yp_at,yp_at] at e4
  exact fun hx => e4 (p4 (e3 (p3 (e2 (p2 (e1 (p1 (e0 (hx)))))))))

theorem t19total (paid : ∀ i, Leaf i → Transfer i) (t : Nat) :
    Transfer (3385647929060349+5699868278390784*t) := by
  by_cases h : t%33554432=4061255
  · have H := Nat.mod_add_div t 33554432
    rw [h] at H
    rw [show 3385647929060349+5699868278390784*t=
      23148621930603892534269+191255842556220631154688*(t/33554432) by omega]
    exact ttail paid _
  · exact t19 paid _ h

theorem tmod8three (paid : ∀ i, Leaf i → Transfer i) (t : Nat) :
    Transfer (535713789864957+1424967069597696*t) := by
  have H : t%2=1 ∨ t%4=0 ∨ t%4=2 := by omega
  rcases H with h|h|h
  · rw [show 535713789864957+1424967069597696*t=
      1960680859462653+2849934139195392*(t/2) by omega]
    exact t11 paid _
  · rw [show 535713789864957+1424967069597696*t=
      535713789864957+5699868278390784*(t/4) by omega]
    exact tminus paid _
  · rw [show 535713789864957+1424967069597696*t=
      3385647929060349+5699868278390784*(t/4) by omega]
    exact t19total paid _

def Candidate (i : Nat) : Prop :=
  (∃ t : Nat, i=97079583812135079+146081389744226304*t) ∨
  (∃ t : Nat, i=535713789864957+1424967069597696*t) ∨
  (∃ t : Nat, i=12647933881445373+45598946227126272*t) ∨
  (∃ t : Nat, i=15854109788040189+22799473113563136*t)

theorem close (paid : ∀ i, Leaf i → Transfer i) (i : Nat) (hc : Candidate i) : Transfer i := by
  rcases hc with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact t167 paid _
  · exact tmod8three paid _
  · exact tgap7 paid _
  · exact tgap8 paid _

#print axioms close
end PortNightFinite
