import Job51Target3ExactGet167
namespace EdgeSpecialGet167
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem five (w : Nat) (get : Rest28Triple.Get (3680513171025914877+5836665117072162816*w)) : Transfer (3680513171025914877+5836665117072162816*w) := by
  have p0 : Transfer ((⟨98368788516756063,155996093442686976⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=3680513171025914877) (d:=5836665117072162816) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have p1 : Transfer ((⟨99710859943644255,158124389448690432⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=3680513171025914877) (d:=5836665117072162816) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have p2 : Transfer ((⟨531791253032769363,843330077059682304⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=3680513171025914877) (d:=5836665117072162816) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have p3 : Transfer ((⟨51815658148743931,82170781731127296⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=3680513171025914877) (d:=5836665117072162816) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have p4 : Transfer ((⟨2593708290969153,4113178245070848⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=3680513171025914877) (d:=5836665117072162816) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have H0 := shift_meet (xp ⟨3680513171025914877,5836665117072162816⟩) 53 (xp ⟨98368788516756063,155996093442686976⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨98368788516756063,155996093442686976⟩) 19 (xp ⟨99710859943644255,158124389448690432⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨99710859943644255,158124389448690432⟩) 0 (xp ⟨531791253032769363,843330077059682304⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨531791253032769363,843330077059682304⟩) 11 (xp ⟨51815658148743931,82170781731127296⟩) 33 (by decide +kernel) w
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨51815658148743931,82170781731127296⟩) 26 (xp ⟨2593708290969153,4113178245070848⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨2593708290969153,4113178245070848⟩) 17 (yp ⟨3680513171025914877,5836665117072162816⟩) 56 (by decide +kernel) w
  rw [yp_at,yp_at] at H5
  exact fun hx => H5 (p4 (H4 (p3 (H3 (p2 (H2 (p1 (H1 (p0 (H0 (hx)))))))))))

theorem q64 (w : Nat) (g : J22Rest28Phase33Q64.Guard w) (get : Rest28Triple.Get (5139679450293955581+11673330234144325632*w)) : Transfer (5139679450293955581+11673330234144325632*w) := by
  have p0 : Transfer ((⟨137367811877427807,311992186885373952⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=5139679450293955581) (d:=11673330234144325632) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have p1 : Transfer ((⟨139241957305816863,316248778897380864⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=5139679450293955581) (d:=11673330234144325632) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have p2 : Transfer ((⟨742623772297689939,1686660154119364608⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=5139679450293955581) (d:=11673330234144325632) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have p3 : Transfer ((⟨72358353581525755,164341563462254592⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=5139679450293955581) (d:=11673330234144325632) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have p4 : Transfer ((⟨3622002852236865,8226356490141696⟩ : Prog).at w) :=
    Rest28Triple.pay (a:=5139679450293955581) (d:=11673330234144325632) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have H0 := shift_meet (xp ⟨5139679450293955581,11673330234144325632⟩) 53 (xp ⟨137367811877427807,311992186885373952⟩) 24 (by decide +kernel) w
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨137367811877427807,311992186885373952⟩) 19 (xp ⟨139241957305816863,316248778897380864⟩) 0 (by decide +kernel) w
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨139241957305816863,316248778897380864⟩) 0 (xp ⟨742623772297689939,1686660154119364608⟩) 4 (by decide +kernel) w
  rw [yp_at,xp_at] at H2
  have HL := shift_meet (yp ⟨742623772297689939,1686660154119364608⟩) 11 ⟨793026459968285108,1801135623563989452⟩ 0 (by decide +kernel) w
  have HR := shift_meet ⟨88114051107587234,200126180395998828⟩ 0 (xp ⟨72358353581525755,164341563462254592⟩) 33 (by decide +kernel) w
  rw [yp_at] at HL
  rw [xp_at] at HR
  dsimp [Prog.at] at HL HR
  have ev : 793026459968285108+1801135623563989452*w=9*J22Rest28Phase33Q64.q w+2 := by unfold J22Rest28Phase33Q64.q; omega
  rw [ev] at HL
  have H3 := fun hx => HR (ReverseQ64.bridge (J22Rest28Phase33Q64.q w) g (HL hx))
  have H4 := shift_meet (yp ⟨72358353581525755,164341563462254592⟩) 26 (xp ⟨3622002852236865,8226356490141696⟩) 9 (by decide +kernel) w
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨3622002852236865,8226356490141696⟩) 17 (yp ⟨5139679450293955581,11673330234144325632⟩) 56 (by decide +kernel) w
  rw [yp_at,yp_at] at H5
  exact fun hx => H5 (p4 (H4 (p3 (H3 (p2 (H2 (p1 (H1 (p0 (H0 (hx)))))))))))
#print axioms five
#print axioms q64
end EdgeSpecialGet167
