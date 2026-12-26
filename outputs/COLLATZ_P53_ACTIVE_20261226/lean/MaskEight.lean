import Comp2635
namespace MaskEight
open Mask167
open RankedUnion
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 800000000
set_option maxRecDepth 16384



def Good (t : Nat) : Prop := t%4=1 ∨ t%8=4 ∨ t%16=14 ∨ t%32=10 ∨ t%64=18 ∨ t%128=66 ∨ t%256=98 ∨ t%256=107
def New (t : Nat) := Good t ∧ t%256≠1 ∧ t%256≠164 ∧ t%256≠165
def mid : Prog := ⟨677029996706036253821,984770902183611232881⟩
def hi : Prog := ⟨2031089990118108761465,2954312706550833698643⟩
theorem tail8 (t : Nat) (h : Good t) : Converges (hi.at t) → Converges (mid.at t) := by
  rcases h with h|h|h|h|h|h|h|h
  · have f := shift_meet ⟨4985402696668942460108,11817250826203334794572⟩ 2 ⟨1661800898889647486702,3939083608734444931524⟩ 2 (by decide +kernel) (t/4)
    dsimp [hi,mid,Prog.at] at f ⊢
    rw [show 2031089990118108761465+2954312706550833698643*t=4985402696668942460108+11817250826203334794572*(t/4) by omega,
        show 677029996706036253821+984770902183611232881*t=1661800898889647486702+3939083608734444931524*(t/4) by omega]
    exact f
  · have f := shift_meet ⟨13848340816321443556037,23634501652406669589144⟩ 3 ⟨4616113605440481185345,7878167217468889863048⟩ 3 (by decide +kernel) (t/8)
    dsimp [hi,mid,Prog.at] at f ⊢
    rw [show 2031089990118108761465+2954312706550833698643*t=13848340816321443556037+23634501652406669589144*(t/8) by omega,
        show 677029996706036253821+984770902183611232881*t=4616113605440481185345+7878167217468889863048*(t/8) by omega]
    exact f
  · have f := shift_meet ⟨43391467881829780542467,47269003304813339178288⟩ 4 ⟨14463822627276593514155,15756334434937779726096⟩ 4 (by decide +kernel) (t/16)
    dsimp [hi,mid,Prog.at] at f ⊢
    rw [show 2031089990118108761465+2954312706550833698643*t=43391467881829780542467+47269003304813339178288*(t/16) by omega,
        show 677029996706036253821+984770902183611232881*t=14463822627276593514155+15756334434937779726096*(t/16) by omega]
    exact f
  · have f := shift_meet ⟨31574217055626445747895,94538006609626678356576⟩ 5 ⟨10524739018542148582631,31512668869875559452192⟩ 5 (by decide +kernel) (t/32)
    dsimp [hi,mid,Prog.at] at f ⊢
    rw [show 2031089990118108761465+2954312706550833698643*t=31574217055626445747895+94538006609626678356576*(t/32) by omega,
        show 677029996706036253821+984770902183611232881*t=10524739018542148582631+31512668869875559452192*(t/32) by omega]
    exact f
  · have f := shift_meet ⟨55208718708033115337039,189076013219253356713152⟩ 6 ⟨18402906236011038445679,63025337739751118904384⟩ 6 (by decide +kernel) (t/64)
    dsimp [hi,mid,Prog.at] at f ⊢
    rw [show 2031089990118108761465+2954312706550833698643*t=55208718708033115337039+189076013219253356713152*(t/64) by omega,
        show 677029996706036253821+984770902183611232881*t=18402906236011038445679+63025337739751118904384*(t/64) by omega]
    exact f
  · have f := shift_meet ⟨197015728622473132871903,378152026438506713426304⟩ 7 ⟨65671909540824377623967,126050675479502237808768⟩ 7 (by decide +kernel) (t/128)
    dsimp [hi,mid,Prog.at] at f ⊢
    rw [show 2031089990118108761465+2954312706550833698643*t=197015728622473132871903+378152026438506713426304*(t/128) by omega,
        show 677029996706036253821+984770902183611232881*t=65671909540824377623967+126050675479502237808768*(t/128) by omega]
    exact f
  · have f := shift_meet ⟨291553735232099811228479,756304052877013426852608⟩ 8 ⟨97184578410699937076159,252101350959004475617536⟩ 8 (by decide +kernel) (t/256)
    dsimp [hi,mid,Prog.at] at f ⊢
    rw [show 2031089990118108761465+2954312706550833698643*t=291553735232099811228479+756304052877013426852608*(t/256) by omega,
        show 677029996706036253821+984770902183611232881*t=97184578410699937076159+252101350959004475617536*(t/256) by omega]
    exact f
  · have f := shift_meet ⟨318142549591057314516266,756304052877013426852608⟩ 8 ⟨106047516530352438172088,252101350959004475617536⟩ 8 (by decide +kernel) (t/256)
    dsimp [hi,mid,Prog.at] at f ⊢
    rw [show 2031089990118108761465+2954312706550833698643*t=318142549591057314516266+756304052877013426852608*(t/256) by omega,
        show 677029996706036253821+984770902183611232881*t=106047516530352438172088+252101350959004475617536*(t/256) by omega]
    exact f

def org (t : Nat) := Var167.org (5,8) t
def Extra (i : Nat) := ∃ t, New t ∧ i=org t
def Candidate (i : Nat) := Comp2635.Candidate i ∨ Extra i
def Union (i : Nat) := Comp2635.Union i ∨ Extra i
theorem residue {i : Nat} (h : Union i) : i%1594323=199290 := by
  rcases h with old|⟨t,_,rfl⟩
  · exact Comp2635.residue old
  · unfold org Var167.org Exit167.a; dsimp; omega
def Get (a : Nat) := ∀ i, LiveNow i → ¬Joint1001.Candidate i → ¬Union i →
    NewDown a i → Transfer i
theorem pay {t : Nat} {p : Prog} (h : Var167.checkLeaf (5,8) p)
    (out : ¬Union (p.at t)) (get : Get (org t)) : Transfer (p.at t) := by
  apply Var167.port h
  intro i l o hi d
  rw [Var167.origin] at d
  exact get i l o (hi.symm ▸ out) d
theorem route (t : Nat) (ht : Good t) (get : Get (org t)) : Transfer (org t) := by
  let j : Prog := ⟨3005628401099208584761,4371823119477393063936⟩
  let p : Prog := ⟨10957366003328685588469,15937986879685052596224⟩
  let b : Prog := ⟨66867160168497407784,97261323672455430408⟩
  let c : Prog := ⟨601804441516476670062,875351913052098873672⟩
  have jo : ¬Union (j.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,j] at hh
    omega
  have po : ¬Union (p.at t) := by
    intro h
    have hh := residue h
    dsimp [Prog.at,p] at hh
    omega
  have jj := pay (p:=j) (by decide +kernel) jo get
  have pp := pay (p:=p) (by decide +kernel) po get
  have l := shift_meet (xp b) 3 (xp j) 18 (by decide +kernel) t
  have r := shift_meet (yp j) 18 hi 0 (by decide +kernel) t
  have z := shift_meet mid 0 (yp b) 3 (by decide +kernel) t
  have x := shift_meet (xp c) 3 (xp p) 69 (by decide +kernel) t
  have y := shift_meet (yp p) 69 (yp c) 3 (by decide +kernel) t
  rw [xp_at,xp_at] at l x
  rw [yp_at,yp_at] at y
  rw [yp_at] at r z
  apply Exit167.odd (5+8*t)
  · rw [show Exit167.b (5+8*t) = b.at t by dsimp [Exit167.b,b,Prog.at]; omega]
    exact fun h => z (tail8 t ht (r (jj (l h))))
  · rw [show Exit167.c (5+8*t) = c.at t by dsimp [Exit167.c,c,Prog.at]; omega]
    exact fun h => y (pp (x h))
theorem priced (t : Nat) (h : Good t) (ih : Below (org t)) : Transfer (org t) :=
  route t h (fun i l _ _ d => ih i l d)
theorem fresh (w : Nat) (hw : New w) : LiveNow (org w) ∧ ¬Comp2635.Candidate (org w) := by
  have pf := Leaf970.prior (5,8) w (by decide +kernel)
  have hh : w%256≠0 := by have g := hw.1; unfold Good at g; omega
  have h2 : w%256≠2 := by have g := hw.1; unfold Good at g; omega
  unfold New at hw
  refine ⟨pf.1,?_⟩
  rintro ((((((((old|⟨j,hj,t,e⟩)|⟨t,e⟩)|⟨q,t,hq,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)|⟨t,e⟩)
  · exact pf.2 old
  · have ok : Var167.keys.all (fun r => decide (r.1%2=0 ∧ r.2%2=0))=true := by decide +kernel
    have par : j.1%2=0 ∧ j.2%2=0 := of_decide_eq_true (List.all_eq_true.mp ok j hj)
    have he : j.2*t%2=0 := by rw [Nat.mul_mod,par.2]; simp
    unfold org Var167.org Exit167.a at e
    dsimp at e
    omega
  · unfold org Var167.org Leaf970.org Exit167.a at e
    dsimp at e
    omega
  · unfold org Var167.org Norm11.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org Sign167.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org C35.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org Imb43.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org Anchor2651.org Exit167.a at e; dsimp at e; omega
  · unfold org Var167.org Comp2635.org Exit167.a at e; dsimp at e; omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Comp2635.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,h|c⟩
    · exact (out h).elim
    · exact c
  · rintro ⟨w,hw,rfl⟩
    exact ⟨(fresh w hw).1,(fresh w hw).2,.inr ⟨w,hw,rfl⟩⟩
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro f i l o
    exact f i l (fun z => o (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl z)))))))))))))))))
  · intro f
    apply Comp2635.remaining_iff.mpr
    intro i l o
    by_cases h : Extra i
    · obtain ⟨w,hw,rfl⟩ := h
      apply route w hw.1
      intro j live old out _
      apply f j live
      rintro ((((((((((((((((prior|u)|v)|p)|q)|d)|e)|x)|y)|z)|g)|s)|a)|b)|cc)|dd)|ee)
      · exact old prior
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl u)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr v)))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr q)))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr d))))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e)))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr x))))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr y)))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr z))))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inl (.inr g)))))))
      · exact out (.inl (.inl (.inl (.inl (.inl (.inr s))))))
      · exact out (.inl (.inl (.inl (.inl (.inr a)))))
      · exact out (.inl (.inl (.inl (.inr b))))
      · exact out (.inl (.inl (.inr cc)))
      · exact out (.inl (.inr dd))
      · exact out (.inr ee)
    · exact f i l (fun z => z.elim o h)
end MaskEight
