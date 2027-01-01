import Init
namespace NineCRT
set_option maxHeartbeats 2000000
def idx (u : Nat) := 1653 + 4096*u
def D (u : Nat) := 249322817956833 + 617673396283947*u
def origin (u : Nat) := 18373266658387 + 53496602689536 * idx u
def Bin (u : Nat) : Prop :=
    D u % 32768 = 2048 ∨
    D u % 32768 = 4096 ∨
    D u % 32768 = 12288 ∨
    D u % 32768 = 14336 ∨
    D u % 32768 = 18432 ∨
    D u % 32768 = 20480 ∨
    D u % 32768 = 26624 ∨
    D u % 32768 = 28672 ∨
    D u % 32768 = 30720
def Tri (u : Nat) : Prop :=
    idx u % 9 = 3 ∨
    idx u % 27 = 26 ∨
    idx u % 81 = 60
def Cut (a : Nat) : Prop := ∃ u, Bin u ∧ Tri u ∧ a=origin u
def Cells (a : Nat) : Prop :=
    (∃ t : Nat, a = 44868622104722261169235+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 73589391979555106346067+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 23328044698597627286611+581595589965365114830848*t) ∨
    (∃ t : Nat, a = 24674330786480416904275+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 182638565098061065376851+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 132377217817103586317395+581595589965365114830848*t) ∨
    (∃ t : Nat, a = 8518897731886941492307+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 37239667606719786669139+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 568573910291127422440531+581595589965365114830848*t) ∨
    (∃ t : Nat, a = 52946338632018998875219+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 146288840725225745699923+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 96027493444268266640467+581595589965365114830848*t) ∨
    (∃ t : Nat, a = 12557755995535310345299+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 170521990307115958817875+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 314125839681280184702035+581595589965365114830848*t) ∨
    (∃ t : Nat, a = 56985196895667367728211+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 85705966770500212905043+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 423175012799786143732819+581595589965365114830848*t) ∨
    (∃ t : Nat, a = 61024055159315736581203+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 25123092815774680110163+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 168726942189938905994323+581595589965365114830848*t) ∨
    (∃ t : Nat, a = 40829763841073892316243+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 134172265934280639140947+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 277776115308444865025107+581595589965365114830848*t) ∨
    (∃ t : Nat, a = 20635472522832048051283+64621732218373901647872*t) ∨
    (∃ t : Nat, a = 49356242397664893228115+193865196655121704943616*t) ∨
    (∃ t : Nat, a = 386825288426950824055891+581595589965365114830848*t)

private theorem quot (x b m q v : Nat) (hb : b<m)
    (e : x+m*q=b+m*v) : ∃ t, x=b+m*t := by
  have h : q≤v := by
    by_cases h : q≤v
    · exact h
    · have h' := Nat.mul_le_mul_left m (show v+1≤q by omega)
      rw [Nat.mul_add, Nat.mul_one] at h'
      omega
  refine ⟨v-q, ?_⟩
  refine Nat.add_right_cancel (m:=m*q) ?_
  rw [e,Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel h]

private theorem affineMod (a b t d m e : Nat) (h : d=m*e) :
    (a+b+d*t)%m = (a+b)%m := by
  rw [h,Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem eqs (u : Nat) (r m b : Nat)
    (h : D u % 32768 = b) (g : idx u % m = r) :
    ∃ x y, D u=b+32768*x ∧ idx u=r+m*y :=
  ⟨D u / 32768, idx u / m, by rw [←h,Nat.mod_add_div], by rw [←g,Nat.mod_add_div]⟩

private theorem crt4_3 (u : Nat) (h : D u % 32768=2048) (g : idx u % 9=3) :
    ∃ t, u=204765+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 2048 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 204765 294912 (84084059486890+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 204478464+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=204478464)
  rw [← Nat.add_assoc, Nat.add_comm 204478464 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 204478464]
  calc
    _ = 204765+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 204478464+294912*84084059486890=204765+24797398151601977379 by decide]
      ac_rfl
    _ = 204765+(204478464+294912*(11051*x+8*y)) := congrArg (Nat.add 204765) eq
    _ = _ := by ac_rfl

private theorem crt4_26 (u : Nat) (h : D u % 32768=2048) (g : idx u % 27=26) :
    ∃ t, u=335837+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 2048 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 335837 884736 (194243231799898+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 1433802752+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=1433802752)
  rw [← Nat.add_assoc, Nat.add_comm 1433802752 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 1433802752]
  calc
    _ = 335837+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 1433802752+884736*194243231799898=335837+171853979931148023843 by decide]
      ac_rfl
    _ = 335837+(1433802752+884736*(25529*x+26*y)) := congrArg (Nat.add 335837) eq
    _ = _ := by ac_rfl

private theorem crt4_60 (u : Nat) (h : D u % 32768=2048) (g : idx u % 81=60) :
    ∃ t, u=106461+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 2048 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 106461 2654208 (230962955904207+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 5192816640+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=5192816640)
  rw [← Nat.add_assoc, Nat.add_comm 5192816640 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 5192816640]
  calc
    _ = 106461+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 5192816640+2654208*230962955904207=106461+613023725269786163235 by decide]
      ac_rfl
    _ = 106461+(5192816640+2654208*(30355*x+80*y)) := congrArg (Nat.add 106461) eq
    _ = _ := by ac_rfl

private theorem crt8_3 (u : Nat) (h : D u % 32768=4096) (g : idx u % 9=3) :
    ∃ t, u=112605+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 4096 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 112605 294912 (84084059486199+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 408170496+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=408170496)
  rw [← Nat.add_assoc, Nat.add_comm 408170496 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 408170496]
  calc
    _ = 112605+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 408170496+294912*84084059486199=112605+24797398151601977379 by decide]
      ac_rfl
    _ = 112605+(408170496+294912*(11051*x+8*y)) := congrArg (Nat.add 112605) eq
    _ = _ := by ac_rfl

private theorem crt8_26 (u : Nat) (h : D u % 32768=4096) (g : idx u % 27=26) :
    ∃ t, u=833501+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 4096 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 833501 884736 (194243231798303+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 2845454336+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=2845454336)
  rw [← Nat.add_assoc, Nat.add_comm 2845454336 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 2845454336]
  calc
    _ = 833501+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 2845454336+884736*194243231798303=833501+171853979931148023843 by decide]
      ac_rfl
    _ = 833501+(2845454336+884736*(25529*x+26*y)) := congrArg (Nat.add 833501) eq
    _ = _ := by ac_rfl

private theorem crt8_60 (u : Nat) (h : D u % 32768=4096) (g : idx u % 81=60) :
    ∃ t, u=604125+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 4096 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 604125 2654208 (230962955902310+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 10228346880+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=10228346880)
  rw [← Nat.add_assoc, Nat.add_comm 10228346880 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 10228346880]
  calc
    _ = 604125+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 10228346880+2654208*230962955902310=604125+613023725269786163235 by decide]
      ac_rfl
    _ = 604125+(10228346880+2654208*(30355*x+80*y)) := congrArg (Nat.add 604125) eq
    _ = _ := by ac_rfl

private theorem crt24_3 (u : Nat) (h : D u % 32768=12288) (g : idx u % 9=3) :
    ∃ t, u=38877+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 12288 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 38877 294912 (84084059483436+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 1222938624+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=1222938624)
  rw [← Nat.add_assoc, Nat.add_comm 1222938624 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 1222938624]
  calc
    _ = 38877+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 1222938624+294912*84084059483436=38877+24797398151601977379 by decide]
      ac_rfl
    _ = 38877+(1222938624+294912*(11051*x+8*y)) := congrArg (Nat.add 38877) eq
    _ = _ := by ac_rfl

private theorem crt24_26 (u : Nat) (h : D u % 32768=12288) (g : idx u % 27=26) :
    ∃ t, u=169949+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 12288 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 169949 884736 (194243231791920+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 8492060672+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=8492060672)
  rw [← Nat.add_assoc, Nat.add_comm 8492060672 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 8492060672]
  calc
    _ = 169949+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 8492060672+884736*194243231791920=169949+171853979931148023843 by decide]
      ac_rfl
    _ = 169949+(8492060672+884736*(25529*x+26*y)) := congrArg (Nat.add 169949) eq
    _ = _ := by ac_rfl

private theorem crt24_60 (u : Nat) (h : D u % 32768=12288) (g : idx u % 81=60) :
    ∃ t, u=2594781+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 12288 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 2594781 2654208 (230962955894722+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 30370467840+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=30370467840)
  rw [← Nat.add_assoc, Nat.add_comm 30370467840 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 30370467840]
  calc
    _ = 2594781+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 30370467840+2654208*230962955894722=2594781+613023725269786163235 by decide]
      ac_rfl
    _ = 2594781+(30370467840+2654208*(30355*x+80*y)) := congrArg (Nat.add 2594781) eq
    _ = _ := by ac_rfl

private theorem crt28_3 (u : Nat) (h : D u % 32768=14336) (g : idx u % 9=3) :
    ∃ t, u=241629+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 14336 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 241629 294912 (84084059482746+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 1426630656+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=1426630656)
  rw [← Nat.add_assoc, Nat.add_comm 1426630656 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 1426630656]
  calc
    _ = 241629+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 1426630656+294912*84084059482746=241629+24797398151601977379 by decide]
      ac_rfl
    _ = 241629+(1426630656+294912*(11051*x+8*y)) := congrArg (Nat.add 241629) eq
    _ = _ := by ac_rfl

private theorem crt28_26 (u : Nat) (h : D u % 32768=14336) (g : idx u % 27=26) :
    ∃ t, u=667613+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 14336 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 667613 884736 (194243231790325+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 9903712256+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=9903712256)
  rw [← Nat.add_assoc, Nat.add_comm 9903712256 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 9903712256]
  calc
    _ = 667613+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 9903712256+884736*194243231790325=667613+171853979931148023843 by decide]
      ac_rfl
    _ = 667613+(9903712256+884736*(25529*x+26*y)) := congrArg (Nat.add 667613) eq
    _ = _ := by ac_rfl

private theorem crt28_60 (u : Nat) (h : D u % 32768=14336) (g : idx u % 81=60) :
    ∃ t, u=438237+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 14336 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 438237 2654208 (230962955892824+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 35405998080+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=35405998080)
  rw [← Nat.add_assoc, Nat.add_comm 35405998080 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 35405998080]
  calc
    _ = 438237+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 35405998080+2654208*230962955892824=438237+613023725269786163235 by decide]
      ac_rfl
    _ = 438237+(35405998080+2654208*(30355*x+80*y)) := congrArg (Nat.add 438237) eq
    _ = _ := by ac_rfl

private theorem crt36_3 (u : Nat) (h : D u % 32768=18432) (g : idx u % 9=3) :
    ∃ t, u=57309+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 18432 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 57309 294912 (84084059481364+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 1834014720+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=1834014720)
  rw [← Nat.add_assoc, Nat.add_comm 1834014720 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 1834014720]
  calc
    _ = 57309+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 1834014720+294912*84084059481364=57309+24797398151601977379 by decide]
      ac_rfl
    _ = 57309+(1834014720+294912*(11051*x+8*y)) := congrArg (Nat.add 57309) eq
    _ = _ := by ac_rfl

private theorem crt36_26 (u : Nat) (h : D u % 32768=18432) (g : idx u % 27=26) :
    ∃ t, u=778205+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 18432 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 778205 884736 (194243231787134+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 12727015424+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=12727015424)
  rw [← Nat.add_assoc, Nat.add_comm 12727015424 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 12727015424]
  calc
    _ = 778205+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 12727015424+884736*194243231787134=778205+171853979931148023843 by decide]
      ac_rfl
    _ = 778205+(12727015424+884736*(25529*x+26*y)) := congrArg (Nat.add 778205) eq
    _ = _ := by ac_rfl

private theorem crt36_60 (u : Nat) (h : D u % 32768=18432) (g : idx u % 81=60) :
    ∃ t, u=1433565+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 18432 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 1433565 2654208 (230962955889030+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 45477058560+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=45477058560)
  rw [← Nat.add_assoc, Nat.add_comm 45477058560 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 45477058560]
  calc
    _ = 1433565+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 45477058560+2654208*230962955889030=1433565+613023725269786163235 by decide]
      ac_rfl
    _ = 1433565+(45477058560+2654208*(30355*x+80*y)) := congrArg (Nat.add 1433565) eq
    _ = _ := by ac_rfl

private theorem crt40_3 (u : Nat) (h : D u % 32768=20480) (g : idx u % 9=3) :
    ∃ t, u=260061+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 20480 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 260061 294912 (84084059480674+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 2037706752+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=2037706752)
  rw [← Nat.add_assoc, Nat.add_comm 2037706752 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 2037706752]
  calc
    _ = 260061+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 2037706752+294912*84084059480674=260061+24797398151601977379 by decide]
      ac_rfl
    _ = 260061+(2037706752+294912*(11051*x+8*y)) := congrArg (Nat.add 260061) eq
    _ = _ := by ac_rfl

private theorem crt40_26 (u : Nat) (h : D u % 32768=20480) (g : idx u % 27=26) :
    ∃ t, u=391133+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 20480 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 391133 884736 (194243231785538+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 14138667008+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=14138667008)
  rw [← Nat.add_assoc, Nat.add_comm 14138667008 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 14138667008]
  calc
    _ = 391133+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 14138667008+884736*194243231785538=391133+171853979931148023843 by decide]
      ac_rfl
    _ = 391133+(14138667008+884736*(25529*x+26*y)) := congrArg (Nat.add 391133) eq
    _ = _ := by ac_rfl

private theorem crt40_60 (u : Nat) (h : D u % 32768=20480) (g : idx u % 81=60) :
    ∃ t, u=1931229+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 20480 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 1931229 2654208 (230962955887133+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 50512588800+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=50512588800)
  rw [← Nat.add_assoc, Nat.add_comm 50512588800 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 50512588800]
  calc
    _ = 1931229+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 50512588800+2654208*230962955887133=1931229+613023725269786163235 by decide]
      ac_rfl
    _ = 1931229+(50512588800+2654208*(30355*x+80*y)) := congrArg (Nat.add 1931229) eq
    _ = _ := by ac_rfl

private theorem crt52_3 (u : Nat) (h : D u % 32768=26624) (g : idx u % 9=3) :
    ∃ t, u=278493+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 26624 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 278493 294912 (84084059478602+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 2648782848+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=2648782848)
  rw [← Nat.add_assoc, Nat.add_comm 2648782848 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 2648782848]
  calc
    _ = 278493+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 2648782848+294912*84084059478602=278493+24797398151601977379 by decide]
      ac_rfl
    _ = 278493+(2648782848+294912*(11051*x+8*y)) := congrArg (Nat.add 278493) eq
    _ = _ := by ac_rfl

private theorem crt52_26 (u : Nat) (h : D u % 32768=26624) (g : idx u % 27=26) :
    ∃ t, u=114653+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 26624 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 114653 884736 (194243231780751+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 18373621760+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=18373621760)
  rw [← Nat.add_assoc, Nat.add_comm 18373621760 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 18373621760]
  calc
    _ = 114653+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 18373621760+884736*194243231780751=114653+171853979931148023843 by decide]
      ac_rfl
    _ = 114653+(18373621760+884736*(25529*x+26*y)) := congrArg (Nat.add 114653) eq
    _ = _ := by ac_rfl

private theorem crt52_60 (u : Nat) (h : D u % 32768=26624) (g : idx u % 81=60) :
    ∃ t, u=770013+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 26624 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 770013 2654208 (230962955881441+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 65619179520+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=65619179520)
  rw [← Nat.add_assoc, Nat.add_comm 65619179520 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 65619179520]
  calc
    _ = 770013+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 65619179520+2654208*230962955881441=770013+613023725269786163235 by decide]
      ac_rfl
    _ = 770013+(65619179520+2654208*(30355*x+80*y)) := congrArg (Nat.add 770013) eq
    _ = _ := by ac_rfl

private theorem crt56_3 (u : Nat) (h : D u % 32768=28672) (g : idx u % 9=3) :
    ∃ t, u=186333+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 28672 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 186333 294912 (84084059477911+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 2852474880+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=2852474880)
  rw [← Nat.add_assoc, Nat.add_comm 2852474880 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 2852474880]
  calc
    _ = 186333+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 2852474880+294912*84084059477911=186333+24797398151601977379 by decide]
      ac_rfl
    _ = 186333+(2852474880+294912*(11051*x+8*y)) := congrArg (Nat.add 186333) eq
    _ = _ := by ac_rfl

private theorem crt56_26 (u : Nat) (h : D u % 32768=28672) (g : idx u % 27=26) :
    ∃ t, u=612317+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 28672 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 612317 884736 (194243231779156+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 19785273344+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=19785273344)
  rw [← Nat.add_assoc, Nat.add_comm 19785273344 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 19785273344]
  calc
    _ = 612317+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 19785273344+884736*194243231779156=612317+171853979931148023843 by decide]
      ac_rfl
    _ = 612317+(19785273344+884736*(25529*x+26*y)) := congrArg (Nat.add 612317) eq
    _ = _ := by ac_rfl

private theorem crt56_60 (u : Nat) (h : D u % 32768=28672) (g : idx u % 81=60) :
    ∃ t, u=1267677+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 28672 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 1267677 2654208 (230962955879544+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 70654709760+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=70654709760)
  rw [← Nat.add_assoc, Nat.add_comm 70654709760 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 70654709760]
  calc
    _ = 1267677+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 70654709760+2654208*230962955879544=1267677+613023725269786163235 by decide]
      ac_rfl
    _ = 1267677+(70654709760+2654208*(30355*x+80*y)) := congrArg (Nat.add 1267677) eq
    _ = _ := by ac_rfl

private theorem crt60_3 (u : Nat) (h : D u % 32768=30720) (g : idx u % 9=3) :
    ∃ t, u=94173+294912*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 3 9 30720 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 94173 294912 (84084059477220+208310202101233*u) (11051*x+8*y) (by decide) ?_
  have eq : 24797398151601977379+61433178322078826497*u = 3056166912+294912*(11051*x+8*y) := by
    calc
      _ = (99459*249322817956833+262144*1653)+(99459*617673396283947+262144*4096)*u := by rfl
      _ = 99459*(249322817956833+617673396283947*u)+262144*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=3056166912)
  rw [← Nat.add_assoc, Nat.add_comm 3056166912 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 3056166912]
  calc
    _ = 94173+(24797398151601977379+(1+294912*208310202101233)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 3056166912+294912*84084059477220=94173+24797398151601977379 by decide]
      ac_rfl
    _ = 94173+(3056166912+294912*(11051*x+8*y)) := congrArg (Nat.add 94173) eq
    _ = _ := by ac_rfl

private theorem crt60_26 (u : Nat) (h : D u % 32768=30720) (g : idx u % 27=26) :
    ∃ t, u=225245+884736*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 26 27 30720 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 225245 884736 (194243231777560+481218998225773*u) (25529*x+26*y) (by decide) ?_
  have eq : 171853979931148023843+425751771614277500929*u = 21196924928+884736*(25529*x+26*y) := by
    calc
      _ = (689283*249322817956833+851968*1653)+(689283*617673396283947+851968*4096)*u := by rfl
      _ = 689283*(249322817956833+617673396283947*u)+851968*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=21196924928)
  rw [← Nat.add_assoc, Nat.add_comm 21196924928 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 21196924928]
  calc
    _ = 225245+(171853979931148023843+(1+884736*481218998225773)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 21196924928+884736*194243231777560=225245+171853979931148023843 by decide]
      ac_rfl
    _ = 225245+(21196924928+884736*(25529*x+26*y)) := congrArg (Nat.add 225245) eq
    _ = _ := by ac_rfl

private theorem crt60_60 (u : Nat) (h : D u % 32768=30720) (g : idx u % 81=60) :
    ∃ t, u=1765341+2654208*t := by
  obtain ⟨x,y,hx,hy⟩ := eqs u 60 81 30720 h g
  unfold D at hx
  unfold idx at hy
  refine quot u 1765341 2654208 (230962955877647+572188596933953*u) (30355*x+80*y) (by decide) ?_
  have eq : 613023725269786163235+1518707551490873524225*u = 75690240000+2654208*(30355*x+80*y) := by
    calc
      _ = (2458755*249322817956833+2621440*1653)+(2458755*617673396283947+2621440*4096)*u := by rfl
      _ = 2458755*(249322817956833+617673396283947*u)+2621440*(1653+4096*u) := by
        simp only [Nat.add_mul,Nat.mul_add,← Nat.mul_assoc]
        ac_rfl
      _ = _ := by
        rw [hx,hy]
        simp only [Nat.mul_add,← Nat.mul_assoc]
        exact Nat.add_add_add_comm _ _ _ _
  apply Nat.add_left_cancel (n:=75690240000)
  rw [← Nat.add_assoc, Nat.add_comm 75690240000 u, Nat.add_assoc, Nat.mul_add, ← Nat.add_assoc 75690240000]
  calc
    _ = 1765341+(613023725269786163235+(1+2654208*572188596933953)*u) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      rw [show 75690240000+2654208*230962955877647=1765341+613023725269786163235 by decide]
      ac_rfl
    _ = 1765341+(75690240000+2654208*(30355*x+80*y)) := congrArg (Nat.add 1765341) eq
    _ = _ := by ac_rfl

theorem exactCells (a : Nat) : Cut a ↔ Cells a := by
  constructor
  · rintro ⟨u,h,g,rfl⟩
    unfold Cells origin idx
    rcases h with h4|h8|h24|h28|h36|h40|h52|h56|h60 <;> rcases g with g3|g26|g60
    · obtain ⟨t,rfl⟩ := crt4_3 u h4 g3
      left; exact ⟨t,by clear h4 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt4_26 u h4 g26
      right; left; exact ⟨t,by clear h4 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt4_60 u h4 g60
      right; right; left; exact ⟨t,by clear h4 g60; omega⟩
    · obtain ⟨t,rfl⟩ := crt8_3 u h8 g3
      right; right; right; left; exact ⟨t,by clear h8 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt8_26 u h8 g26
      right; right; right; right; left; exact ⟨t,by clear h8 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt8_60 u h8 g60
      right; right; right; right; right; left; exact ⟨t,by clear h8 g60; omega⟩
    · obtain ⟨t,rfl⟩ := crt24_3 u h24 g3
      right; right; right; right; right; right; left; exact ⟨t,by clear h24 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt24_26 u h24 g26
      right; right; right; right; right; right; right; left; exact ⟨t,by clear h24 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt24_60 u h24 g60
      right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h24 g60; omega⟩
    · obtain ⟨t,rfl⟩ := crt28_3 u h28 g3
      right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h28 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt28_26 u h28 g26
      right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h28 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt28_60 u h28 g60
      right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h28 g60; omega⟩
    · obtain ⟨t,rfl⟩ := crt36_3 u h36 g3
      right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h36 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt36_26 u h36 g26
      right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h36 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt36_60 u h36 g60
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h36 g60; omega⟩
    · obtain ⟨t,rfl⟩ := crt40_3 u h40 g3
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h40 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt40_26 u h40 g26
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h40 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt40_60 u h40 g60
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h40 g60; omega⟩
    · obtain ⟨t,rfl⟩ := crt52_3 u h52 g3
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h52 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt52_26 u h52 g26
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h52 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt52_60 u h52 g60
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h52 g60; omega⟩
    · obtain ⟨t,rfl⟩ := crt56_3 u h56 g3
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h56 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt56_26 u h56 g26
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h56 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt56_60 u h56 g60
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h56 g60; omega⟩
    · obtain ⟨t,rfl⟩ := crt60_3 u h60 g3
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h60 g3; omega⟩
    · obtain ⟨t,rfl⟩ := crt60_26 u h60 g26
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨t,by clear h60 g26; omega⟩
    · obtain ⟨t,rfl⟩ := crt60_60 u h60 g60
      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; exact ⟨t,by clear h60 g60; omega⟩
  · intro hc
    rcases hc with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
    · refine ⟨204765+294912*t,?_,?_,?_⟩
      · unfold Bin D
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨335837+884736*t,?_,?_,?_⟩
      · unfold Bin D
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨106461+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨112605+294912*t,?_,?_,?_⟩
      · unfold Bin D
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨833501+884736*t,?_,?_,?_⟩
      · unfold Bin D
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨604125+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨38877+294912*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨169949+884736*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨2594781+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨241629+294912*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨667613+884736*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨438237+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨57309+294912*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨778205+884736*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨1433565+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨260061+294912*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨391133+884736*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨1931229+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨278493+294912*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨114653+884736*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨770013+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨186333+294912*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨612317+884736*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨1267677+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨94173+294912*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 5559060566555523 (by decide)]
      · unfold Tri idx
        left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨225245+884736*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 16677181699666569 (by decide)]
      · unfold Tri idx
        right; left; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega
    · refine ⟨1765341+2654208*t,?_,?_,?_⟩
      · unfold Bin D
        right; right; right; right; right; right; right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 50031545098999707 (by decide)]
      · unfold Tri idx
        right; right; rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,affineMod _ _ _ _ _ 134217728 (by decide)]
      · unfold origin idx; omega

#print axioms exactCells
end NineCRT
