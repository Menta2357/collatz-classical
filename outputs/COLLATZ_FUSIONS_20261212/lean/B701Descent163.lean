import B701Meet183

namespace B701Descent163
open Nexo701
open B701Meet183 (Y)

/-- Historical A7–S1, r = 14, B = 1, 3 ∣ d. -/
def start (h : Nat) := Y (2 + 2^50 * h)
def target (h : Nat) := 306493283663115685092059777403674998066302773 + 145557834293068928043467566190278008218249525830565939618481 * h

/-- Count the odd inputs among the first k abbreviated steps. -/
def oddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => oddSteps k x + run k x % 2

private theorem step0 (h : Nat) : run 0 (start h) = 772577887747375232948410890513312535765668839 + 366907759997857313071535079511350966597898702412902482051072*h ∧ oddSteps 0 (start h) = 0 := by
  refine ⟨?_, rfl⟩
  simp only [run, start, Y]
  omega
private theorem step1 (h : Nat) : run 1 (start h) = 1158866831621062849422616335769968803648503259 + 550361639996785969607302619267026449896848053619353723076608*h ∧ oddSteps 1 (start h) = 1 := by
  obtain ⟨hv, hc⟩ := step0 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step2 (h : Nat) : run 2 (start h) = 1738300247431594274133924503654953205472754889 + 825542459995178954410953928900539674845272080429030584614912*h ∧ oddSteps 2 (start h) = 2 := by
  obtain ⟨hv, hc⟩ := step1 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step3 (h : Nat) : run 3 (start h) = 2607450371147391411200886755482429808209132334 + 1238313689992768431616430893350809512267908120643545876922368*h ∧ oddSteps 3 (start h) = 3 := by
  obtain ⟨hv, hc⟩ := step2 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step4 (h : Nat) : run 4 (start h) = 1303725185573695705600443377741214904104566167 + 619156844996384215808215446675404756133954060321772938461184*h ∧ oddSteps 4 (start h) = 3 := by
  obtain ⟨hv, hc⟩ := step3 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step5 (h : Nat) : run 5 (start h) = 1955587778360543558400665066611822356156849251 + 928735267494576323712323170013107134200931090482659407691776*h ∧ oddSteps 5 (start h) = 4 := by
  obtain ⟨hv, hc⟩ := step4 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step6 (h : Nat) : run 6 (start h) = 2933381667540815337600997599917733534235273877 + 1393102901241864485568484755019660701301396635723989111537664*h ∧ oddSteps 6 (start h) = 5 := by
  obtain ⟨hv, hc⟩ := step5 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step7 (h : Nat) : run 7 (start h) = 4400072501311223006401496399876600301352910816 + 2089654351862796728352727132529491051952094953585983667306496*h ∧ oddSteps 7 (start h) = 6 := by
  obtain ⟨hv, hc⟩ := step6 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step8 (h : Nat) : run 8 (start h) = 2200036250655611503200748199938300150676455408 + 1044827175931398364176363566264745525976047476792991833653248*h ∧ oddSteps 8 (start h) = 6 := by
  obtain ⟨hv, hc⟩ := step7 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step9 (h : Nat) : run 9 (start h) = 1100018125327805751600374099969150075338227704 + 522413587965699182088181783132372762988023738396495916826624*h ∧ oddSteps 9 (start h) = 6 := by
  obtain ⟨hv, hc⟩ := step8 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step10 (h : Nat) : run 10 (start h) = 550009062663902875800187049984575037669113852 + 261206793982849591044090891566186381494011869198247958413312*h ∧ oddSteps 10 (start h) = 6 := by
  obtain ⟨hv, hc⟩ := step9 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step11 (h : Nat) : run 11 (start h) = 275004531331951437900093524992287518834556926 + 130603396991424795522045445783093190747005934599123979206656*h ∧ oddSteps 11 (start h) = 6 := by
  obtain ⟨hv, hc⟩ := step10 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step12 (h : Nat) : run 12 (start h) = 137502265665975718950046762496143759417278463 + 65301698495712397761022722891546595373502967299561989603328*h ∧ oddSteps 12 (start h) = 6 := by
  obtain ⟨hv, hc⟩ := step11 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step13 (h : Nat) : run 13 (start h) = 206253398498963578425070143744215639125917695 + 97952547743568596641534084337319893060254450949342984404992*h ∧ oddSteps 13 (start h) = 7 := by
  obtain ⟨hv, hc⟩ := step12 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step14 (h : Nat) : run 14 (start h) = 309380097748445367637605215616323458688876543 + 146928821615352894962301126505979839590381676424014476607488*h ∧ oddSteps 14 (start h) = 8 := by
  obtain ⟨hv, hc⟩ := step13 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step15 (h : Nat) : run 15 (start h) = 464070146622668051456407823424485188033314815 + 220393232423029342443451689758969759385572514636021714911232*h ∧ oddSteps 15 (start h) = 9 := by
  obtain ⟨hv, hc⟩ := step14 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step16 (h : Nat) : run 16 (start h) = 696105219934002077184611735136727782049972223 + 330589848634544013665177534638454639078358771954032572366848*h ∧ oddSteps 16 (start h) = 10 := by
  obtain ⟨hv, hc⟩ := step15 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step17 (h : Nat) : run 17 (start h) = 1044157829901003115776917602705091673074958335 + 495884772951816020497766301957681958617538157931048858550272*h ∧ oddSteps 17 (start h) = 11 := by
  obtain ⟨hv, hc⟩ := step16 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step18 (h : Nat) : run 18 (start h) = 1566236744851504673665376404057637509612437503 + 743827159427724030746649452936522937926307236896573287825408*h ∧ oddSteps 18 (start h) = 12 := by
  obtain ⟨hv, hc⟩ := step17 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step19 (h : Nat) : run 19 (start h) = 2349355117277257010498064606086456264418656255 + 1115740739141586046119974179404784406889460855344859931738112*h ∧ oddSteps 19 (start h) = 13 := by
  obtain ⟨hv, hc⟩ := step18 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step20 (h : Nat) : run 20 (start h) = 3524032675915885515747096909129684396627984383 + 1673611108712379069179961269107176610334191283017289897607168*h ∧ oddSteps 20 (start h) = 14 := by
  obtain ⟨hv, hc⟩ := step19 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step21 (h : Nat) : run 21 (start h) = 5286049013873828273620645363694526594941976575 + 2510416663068568603769941903660764915501286924525934846410752*h ∧ oddSteps 21 (start h) = 15 := by
  obtain ⟨hv, hc⟩ := step20 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step22 (h : Nat) : run 22 (start h) = 7929073520810742410430968045541789892412964863 + 3765624994602852905654912855491147373251930386788902269616128*h ∧ oddSteps 22 (start h) = 16 := by
  obtain ⟨hv, hc⟩ := step21 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step23 (h : Nat) : run 23 (start h) = 11893610281216113615646452068312684838619447295 + 5648437491904279358482369283236721059877895580183353404424192*h ∧ oddSteps 23 (start h) = 17 := by
  obtain ⟨hv, hc⟩ := step22 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step24 (h : Nat) : run 24 (start h) = 17840415421824170423469678102469027257929170943 + 8472656237856419037723553924855081589816843370275030106636288*h ∧ oddSteps 24 (start h) = 18 := by
  obtain ⟨hv, hc⟩ := step23 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step25 (h : Nat) : run 25 (start h) = 26760623132736255635204517153703540886893756415 + 12708984356784628556585330887282622384725265055412545159954432*h ∧ oddSteps 25 (start h) = 19 := by
  obtain ⟨hv, hc⟩ := step24 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step26 (h : Nat) : run 26 (start h) = 40140934699104383452806775730555311330340634623 + 19063476535176942834877996330923933577087897583118817739931648*h ∧ oddSteps 26 (start h) = 20 := by
  obtain ⟨hv, hc⟩ := step25 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step27 (h : Nat) : run 27 (start h) = 60211402048656575179210163595832966995510951935 + 28595214802765414252316994496385900365631846374678226609897472*h ∧ oddSteps 27 (start h) = 21 := by
  obtain ⟨hv, hc⟩ := step26 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step28 (h : Nat) : run 28 (start h) = 90317103072984862768815245393749450493266427903 + 42892822204148121378475491744578850548447769562017339914846208*h ∧ oddSteps 28 (start h) = 22 := by
  obtain ⟨hv, hc⟩ := step27 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step29 (h : Nat) : run 29 (start h) = 135475654609477294153222868090624175739899641855 + 64339233306222182067713237616868275822671654343026009872269312*h ∧ oddSteps 29 (start h) = 23 := by
  obtain ⟨hv, hc⟩ := step28 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step30 (h : Nat) : run 30 (start h) = 203213481914215941229834302135936263609849462783 + 96508849959333273101569856425302413734007481514539014808403968*h ∧ oddSteps 30 (start h) = 24 := by
  obtain ⟨hv, hc⟩ := step29 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step31 (h : Nat) : run 31 (start h) = 304820222871323911844751453203904395414774194175 + 144763274938999909652354784637953620601011222271808522212605952*h ∧ oddSteps 31 (start h) = 25 := by
  obtain ⟨hv, hc⟩ := step30 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step32 (h : Nat) : run 32 (start h) = 457230334306985867767127179805856593122161291263 + 217144912408499864478532176956930430901516833407712783318908928*h ∧ oddSteps 32 (start h) = 26 := by
  obtain ⟨hv, hc⟩ := step31 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step33 (h : Nat) : run 33 (start h) = 685845501460478801650690769708784889683241936895 + 325717368612749796717798265435395646352275250111569174978363392*h ∧ oddSteps 33 (start h) = 27 := by
  obtain ⟨hv, hc⟩ := step32 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step34 (h : Nat) : run 34 (start h) = 1028768252190718202476036154563177334524862905343 + 488576052919124695076697398153093469528412875167353762467545088*h ∧ oddSteps 34 (start h) = 28 := by
  obtain ⟨hv, hc⟩ := step33 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step35 (h : Nat) : run 35 (start h) = 1543152378286077303714054231844766001787294358015 + 732864079378687042615046097229640204292619312751030643701317632*h ∧ oddSteps 35 (start h) = 29 := by
  obtain ⟨hv, hc⟩ := step34 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step36 (h : Nat) : run 36 (start h) = 2314728567429115955571081347767149002680941537023 + 1099296119068030563922569145844460306438928969126545965551976448*h ∧ oddSteps 36 (start h) = 30 := by
  obtain ⟨hv, hc⟩ := step35 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step37 (h : Nat) : run 37 (start h) = 3472092851143673933356622021650723504021412305535 + 1648944178602045845883853718766690459658393453689818948327964672*h ∧ oddSteps 37 (start h) = 31 := by
  obtain ⟨hv, hc⟩ := step36 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step38 (h : Nat) : run 38 (start h) = 5208139276715510900034933032476085256032118458303 + 2473416267903068768825780578150035689487590180534728422491947008*h ∧ oddSteps 38 (start h) = 32 := by
  obtain ⟨hv, hc⟩ := step37 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step39 (h : Nat) : run 39 (start h) = 7812208915073266350052399548714127884048177687455 + 3710124401854603153238670867225053534231385270802092633737920512*h ∧ oddSteps 39 (start h) = 33 := by
  obtain ⟨hv, hc⟩ := step38 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step40 (h : Nat) : run 40 (start h) = 11718313372609899525078599323071191826072266531183 + 5565186602781904729858006300837580301347077906203138950606880768*h ∧ oddSteps 40 (start h) = 34 := by
  obtain ⟨hv, hc⟩ := step39 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step41 (h : Nat) : run 41 (start h) = 17577470058914849287617898984606787739108399796775 + 8347779904172857094787009451256370452020616859304708425910321152*h ∧ oddSteps 41 (start h) = 35 := by
  obtain ⟨hv, hc⟩ := step40 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step42 (h : Nat) : run 42 (start h) = 26366205088372273931426848476910181608662599695163 + 12521669856259285642180514176884555678030925288957062638865481728*h ∧ oddSteps 42 (start h) = 36 := by
  obtain ⟨hv, hc⟩ := step41 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step43 (h : Nat) : run 43 (start h) = 39549307632558410897140272715365272412993899542745 + 18782504784388928463270771265326833517046387933435593958298222592*h ∧ oddSteps 43 (start h) = 37 := by
  obtain ⟨hv, hc⟩ := step42 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step44 (h : Nat) : run 44 (start h) = 59323961448837616345710409073047908619490849314118 + 28173757176583392694906156897990250275569581900153390937447333888*h ∧ oddSteps 44 (start h) = 38 := by
  obtain ⟨hv, hc⟩ := step43 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step45 (h : Nat) : run 45 (start h) = 29661980724418808172855204536523954309745424657059 + 14086878588291696347453078448995125137784790950076695468723666944*h ∧ oddSteps 45 (start h) = 38 := by
  obtain ⟨hv, hc⟩ := step44 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step46 (h : Nat) : run 46 (start h) = 44492971086628212259282806804785931464618136985589 + 21130317882437544521179617673492687706677186425115043203085500416*h ∧ oddSteps 46 (start h) = 39 := by
  obtain ⟨hv, hc⟩ := step45 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step47 (h : Nat) : run 47 (start h) = 66739456629942318388924210207178897196927205478384 + 31695476823656316781769426510239031560015779637672564804628250624*h ∧ oddSteps 47 (start h) = 40 := by
  obtain ⟨hv, hc⟩ := step46 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step48 (h : Nat) : run 48 (start h) = 33369728314971159194462105103589448598463602739192 + 15847738411828158390884713255119515780007889818836282402314125312*h ∧ oddSteps 48 (start h) = 40 := by
  obtain ⟨hv, hc⟩ := step47 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step49 (h : Nat) : run 49 (start h) = 16684864157485579597231052551794724299231801369596 + 7923869205914079195442356627559757890003944909418141201157062656*h ∧ oddSteps 49 (start h) = 40 := by
  obtain ⟨hv, hc⟩ := step48 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step50 (h : Nat) : run 50 (start h) = 8342432078742789798615526275897362149615900684798 + 3961934602957039597721178313779878945001972454709070600578531328*h ∧ oddSteps 50 (start h) = 40 := by
  obtain ⟨hv, hc⟩ := step49 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step51 (h : Nat) : run 51 (start h) = 4171216039371394899307763137948681074807950342399 + 1980967301478519798860589156889939472500986227354535300289265664*h ∧ oddSteps 51 (start h) = 40 := by
  obtain ⟨hv, hc⟩ := step50 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step52 (h : Nat) : run 52 (start h) = 6256824059057092348961644706923021612211925513599 + 2971450952217779698290883735334909208751479341031802950433898496*h ∧ oddSteps 52 (start h) = 41 := by
  obtain ⟨hv, hc⟩ := step51 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step53 (h : Nat) : run 53 (start h) = 9385236088585638523442467060384532418317888270399 + 4457176428326669547436325603002363813127219011547704425650847744*h ∧ oddSteps 53 (start h) = 42 := by
  obtain ⟨hv, hc⟩ := step52 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step54 (h : Nat) : run 54 (start h) = 14077854132878457785163700590576798627476832405599 + 6685764642490004321154488404503545719690828517321556638476271616*h ∧ oddSteps 54 (start h) = 43 := by
  obtain ⟨hv, hc⟩ := step53 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step55 (h : Nat) : run 55 (start h) = 21116781199317686677745550885865197941215248608399 + 10028646963735006481731732606755318579536242775982334957714407424*h ∧ oddSteps 55 (start h) = 44 := by
  obtain ⟨hv, hc⟩ := step54 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step56 (h : Nat) : run 56 (start h) = 31675171798976530016618326328797796911822872912599 + 15042970445602509722597598910132977869304364163973502436571611136*h ∧ oddSteps 56 (start h) = 45 := by
  obtain ⟨hv, hc⟩ := step55 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step57 (h : Nat) : run 57 (start h) = 47512757698464795024927489493196695367734309368899 + 22564455668403764583896398365199466803956546245960253654857416704*h ∧ oddSteps 57 (start h) = 46 := by
  obtain ⟨hv, hc⟩ := step56 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step58 (h : Nat) : run 58 (start h) = 71269136547697192537391234239795043051601464053349 + 33846683502605646875844597547799200205934819368940380482286125056*h ∧ oddSteps 58 (start h) = 47 := by
  obtain ⟨hv, hc⟩ := step57 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step59 (h : Nat) : run 59 (start h) = 106903704821545788806086851359692564577402196080024 + 50770025253908470313766896321698800308902229053410570723429187584*h ∧ oddSteps 59 (start h) = 48 := by
  obtain ⟨hv, hc⟩ := step58 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step60 (h : Nat) : run 60 (start h) = 53451852410772894403043425679846282288701098040012 + 25385012626954235156883448160849400154451114526705285361714593792*h ∧ oddSteps 60 (start h) = 48 := by
  obtain ⟨hv, hc⟩ := step59 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step61 (h : Nat) : run 61 (start h) = 26725926205386447201521712839923141144350549020006 + 12692506313477117578441724080424700077225557263352642680857296896*h ∧ oddSteps 61 (start h) = 48 := by
  obtain ⟨hv, hc⟩ := step60 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step62 (h : Nat) : run 62 (start h) = 13362963102693223600760856419961570572175274510003 + 6346253156738558789220862040212350038612778631676321340428648448*h ∧ oddSteps 62 (start h) = 48 := by
  obtain ⟨hv, hc⟩ := step61 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step63 (h : Nat) : run 63 (start h) = 20044444654039835401141284629942355858262911765005 + 9519379735107838183831293060318525057919167947514482010642972672*h ∧ oddSteps 63 (start h) = 49 := by
  obtain ⟨hv, hc⟩ := step62 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step64 (h : Nat) : run 64 (start h) = 30066666981059753101711926944913533787394367647508 + 14279069602661757275746939590477787586878751921271723015964459008*h ∧ oddSteps 64 (start h) = 50 := by
  obtain ⟨hv, hc⟩ := step63 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step65 (h : Nat) : run 65 (start h) = 15033333490529876550855963472456766893697183823754 + 7139534801330878637873469795238893793439375960635861507982229504*h ∧ oddSteps 65 (start h) = 50 := by
  obtain ⟨hv, hc⟩ := step64 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step66 (h : Nat) : run 66 (start h) = 7516666745264938275427981736228383446848591911877 + 3569767400665439318936734897619446896719687980317930753991114752*h ∧ oddSteps 66 (start h) = 50 := by
  obtain ⟨hv, hc⟩ := step65 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step67 (h : Nat) : run 67 (start h) = 11275000117897407413141972604342575170272887867816 + 5354651100998158978405102346429170345079531970476896130986672128*h ∧ oddSteps 67 (start h) = 51 := by
  obtain ⟨hv, hc⟩ := step66 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step68 (h : Nat) : run 68 (start h) = 5637500058948703706570986302171287585136443933908 + 2677325550499079489202551173214585172539765985238448065493336064*h ∧ oddSteps 68 (start h) = 51 := by
  obtain ⟨hv, hc⟩ := step67 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step69 (h : Nat) : run 69 (start h) = 2818750029474351853285493151085643792568221966954 + 1338662775249539744601275586607292586269882992619224032746668032*h ∧ oddSteps 69 (start h) = 51 := by
  obtain ⟨hv, hc⟩ := step68 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step70 (h : Nat) : run 70 (start h) = 1409375014737175926642746575542821896284110983477 + 669331387624769872300637793303646293134941496309612016373334016*h ∧ oddSteps 70 (start h) = 51 := by
  obtain ⟨hv, hc⟩ := step69 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step71 (h : Nat) : run 71 (start h) = 2114062522105763889964119863314232844426166475216 + 1003997081437154808450956689955469439702412244464418024560001024*h ∧ oddSteps 71 (start h) = 52 := by
  obtain ⟨hv, hc⟩ := step70 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step72 (h : Nat) : run 72 (start h) = 1057031261052881944982059931657116422213083237608 + 501998540718577404225478344977734719851206122232209012280000512*h ∧ oddSteps 72 (start h) = 52 := by
  obtain ⟨hv, hc⟩ := step71 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step73 (h : Nat) : run 73 (start h) = 528515630526440972491029965828558211106541618804 + 250999270359288702112739172488867359925603061116104506140000256*h ∧ oddSteps 73 (start h) = 52 := by
  obtain ⟨hv, hc⟩ := step72 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step74 (h : Nat) : run 74 (start h) = 264257815263220486245514982914279105553270809402 + 125499635179644351056369586244433679962801530558052253070000128*h ∧ oddSteps 74 (start h) = 52 := by
  obtain ⟨hv, hc⟩ := step73 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step75 (h : Nat) : run 75 (start h) = 132128907631610243122757491457139552776635404701 + 62749817589822175528184793122216839981400765279026126535000064*h ∧ oddSteps 75 (start h) = 52 := by
  obtain ⟨hv, hc⟩ := step74 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step76 (h : Nat) : run 76 (start h) = 198193361447415364684136237185709329164953107052 + 94124726384733263292277189683325259972101147918539189802500096*h ∧ oddSteps 76 (start h) = 53 := by
  obtain ⟨hv, hc⟩ := step75 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step77 (h : Nat) : run 77 (start h) = 99096680723707682342068118592854664582476553526 + 47062363192366631646138594841662629986050573959269594901250048*h ∧ oddSteps 77 (start h) = 53 := by
  obtain ⟨hv, hc⟩ := step76 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step78 (h : Nat) : run 78 (start h) = 49548340361853841171034059296427332291238276763 + 23531181596183315823069297420831314993025286979634797450625024*h ∧ oddSteps 78 (start h) = 53 := by
  obtain ⟨hv, hc⟩ := step77 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step79 (h : Nat) : run 79 (start h) = 74322510542780761756551088944640998436857415145 + 35296772394274973734603946131246972489537930469452196175937536*h ∧ oddSteps 79 (start h) = 54 := by
  obtain ⟨hv, hc⟩ := step78 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step80 (h : Nat) : run 80 (start h) = 111483765814171142634826633416961497655286122718 + 52945158591412460601905919196870458734306895704178294263906304*h ∧ oddSteps 80 (start h) = 55 := by
  obtain ⟨hv, hc⟩ := step79 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step81 (h : Nat) : run 81 (start h) = 55741882907085571317413316708480748827643061359 + 26472579295706230300952959598435229367153447852089147131953152*h ∧ oddSteps 81 (start h) = 55 := by
  obtain ⟨hv, hc⟩ := step80 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step82 (h : Nat) : run 82 (start h) = 83612824360628356976119975062721123241464592039 + 39708868943559345451429439397652844050730171778133720697929728*h ∧ oddSteps 82 (start h) = 56 := by
  obtain ⟨hv, hc⟩ := step81 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step83 (h : Nat) : run 83 (start h) = 125419236540942535464179962594081684862196888059 + 59563303415339018177144159096479266076095257667200581046894592*h ∧ oddSteps 83 (start h) = 57 := by
  obtain ⟨hv, hc⟩ := step82 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step84 (h : Nat) : run 84 (start h) = 188128854811413803196269943891122527293295332089 + 89344955123008527265716238644718899114142886500800871570341888*h ∧ oddSteps 84 (start h) = 58 := by
  obtain ⟨hv, hc⟩ := step83 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step85 (h : Nat) : run 85 (start h) = 282193282217120704794404915836683790939942998134 + 134017432684512790898574357967078348671214329751201307355512832*h ∧ oddSteps 85 (start h) = 59 := by
  obtain ⟨hv, hc⟩ := step84 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step86 (h : Nat) : run 86 (start h) = 141096641108560352397202457918341895469971499067 + 67008716342256395449287178983539174335607164875600653677756416*h ∧ oddSteps 86 (start h) = 59 := by
  obtain ⟨hv, hc⟩ := step85 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step87 (h : Nat) : run 87 (start h) = 211644961662840528595803686877512843204957248601 + 100513074513384593173930768475308761503410747313400980516634624*h ∧ oddSteps 87 (start h) = 60 := by
  obtain ⟨hv, hc⟩ := step86 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step88 (h : Nat) : run 88 (start h) = 317467442494260792893705530316269264807435872902 + 150769611770076889760896152712963142255116120970101470774951936*h ∧ oddSteps 88 (start h) = 61 := by
  obtain ⟨hv, hc⟩ := step87 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step89 (h : Nat) : run 89 (start h) = 158733721247130396446852765158134632403717936451 + 75384805885038444880448076356481571127558060485050735387475968*h ∧ oddSteps 89 (start h) = 61 := by
  obtain ⟨hv, hc⟩ := step88 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step90 (h : Nat) : run 90 (start h) = 238100581870695594670279147737201948605576904677 + 113077208827557667320672114534722356691337090727576103081213952*h ∧ oddSteps 90 (start h) = 62 := by
  obtain ⟨hv, hc⟩ := step89 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step91 (h : Nat) : run 91 (start h) = 357150872806043392005418721605802922908365357016 + 169615813241336500981008171802083535037005636091364154621820928*h ∧ oddSteps 91 (start h) = 63 := by
  obtain ⟨hv, hc⟩ := step90 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step92 (h : Nat) : run 92 (start h) = 178575436403021696002709360802901461454182678508 + 84807906620668250490504085901041767518502818045682077310910464*h ∧ oddSteps 92 (start h) = 63 := by
  obtain ⟨hv, hc⟩ := step91 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step93 (h : Nat) : run 93 (start h) = 89287718201510848001354680401450730727091339254 + 42403953310334125245252042950520883759251409022841038655455232*h ∧ oddSteps 93 (start h) = 63 := by
  obtain ⟨hv, hc⟩ := step92 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step94 (h : Nat) : run 94 (start h) = 44643859100755424000677340200725365363545669627 + 21201976655167062622626021475260441879625704511420519327727616*h ∧ oddSteps 94 (start h) = 63 := by
  obtain ⟨hv, hc⟩ := step93 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step95 (h : Nat) : run 95 (start h) = 66965788651133136001016010301088048045318504441 + 31802964982750593933939032212890662819438556767130778991591424*h ∧ oddSteps 95 (start h) = 64 := by
  obtain ⟨hv, hc⟩ := step94 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step96 (h : Nat) : run 96 (start h) = 100448682976699704001524015451632072067977756662 + 47704447474125890900908548319335994229157835150696168487387136*h ∧ oddSteps 96 (start h) = 65 := by
  obtain ⟨hv, hc⟩ := step95 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step97 (h : Nat) : run 97 (start h) = 50224341488349852000762007725816036033988878331 + 23852223737062945450454274159667997114578917575348084243693568*h ∧ oddSteps 97 (start h) = 65 := by
  obtain ⟨hv, hc⟩ := step96 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step98 (h : Nat) : run 98 (start h) = 75336512232524778001143011588724054050983317497 + 35778335605594418175681411239501995671868376363022126365540352*h ∧ oddSteps 98 (start h) = 66 := by
  obtain ⟨hv, hc⟩ := step97 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step99 (h : Nat) : run 99 (start h) = 113004768348787167001714517383086081076474976246 + 53667503408391627263522116859252993507802564544533189548310528*h ∧ oddSteps 99 (start h) = 67 := by
  obtain ⟨hv, hc⟩ := step98 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step100 (h : Nat) : run 100 (start h) = 56502384174393583500857258691543040538237488123 + 26833751704195813631761058429626496753901282272266594774155264*h ∧ oddSteps 100 (start h) = 67 := by
  obtain ⟨hv, hc⟩ := step99 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step101 (h : Nat) : run 101 (start h) = 84753576261590375251285888037314560807356232185 + 40250627556293720447641587644439745130851923408399892161232896*h ∧ oddSteps 101 (start h) = 68 := by
  obtain ⟨hv, hc⟩ := step100 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step102 (h : Nat) : run 102 (start h) = 127130364392385562876928832055971841211034348278 + 60375941334440580671462381466659617696277885112599838241849344*h ∧ oddSteps 102 (start h) = 69 := by
  obtain ⟨hv, hc⟩ := step101 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step103 (h : Nat) : run 103 (start h) = 63565182196192781438464416027985920605517174139 + 30187970667220290335731190733329808848138942556299919120924672*h ∧ oddSteps 103 (start h) = 69 := by
  obtain ⟨hv, hc⟩ := step102 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step104 (h : Nat) : run 104 (start h) = 95347773294289172157696624041978880908275761209 + 45281956000830435503596786099994713272208413834449878681387008*h ∧ oddSteps 104 (start h) = 70 := by
  obtain ⟨hv, hc⟩ := step103 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step105 (h : Nat) : run 105 (start h) = 143021659941433758236544936062968321362413641814 + 67922934001245653255395179149992069908312620751674818022080512*h ∧ oddSteps 105 (start h) = 71 := by
  obtain ⟨hv, hc⟩ := step104 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step106 (h : Nat) : run 106 (start h) = 71510829970716879118272468031484160681206820907 + 33961467000622826627697589574996034954156310375837409011040256*h ∧ oddSteps 106 (start h) = 71 := by
  obtain ⟨hv, hc⟩ := step105 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step107 (h : Nat) : run 107 (start h) = 107266244956075318677408702047226241021810231361 + 50942200500934239941546384362494052431234465563756113516560384*h ∧ oddSteps 107 (start h) = 72 := by
  obtain ⟨hv, hc⟩ := step106 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step108 (h : Nat) : run 108 (start h) = 160899367434112978016113053070839361532715347042 + 76413300751401359912319576543741078646851698345634170274840576*h ∧ oddSteps 108 (start h) = 73 := by
  obtain ⟨hv, hc⟩ := step107 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step109 (h : Nat) : run 109 (start h) = 80449683717056489008056526535419680766357673521 + 38206650375700679956159788271870539323425849172817085137420288*h ∧ oddSteps 109 (start h) = 73 := by
  obtain ⟨hv, hc⟩ := step108 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step110 (h : Nat) : run 110 (start h) = 120674525575584733512084789803129521149536510282 + 57309975563551019934239682407805808985138773759225627706130432*h ∧ oddSteps 110 (start h) = 74 := by
  obtain ⟨hv, hc⟩ := step109 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step111 (h : Nat) : run 111 (start h) = 60337262787792366756042394901564760574768255141 + 28654987781775509967119841203902904492569386879612813853065216*h ∧ oddSteps 111 (start h) = 74 := by
  obtain ⟨hv, hc⟩ := step110 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step112 (h : Nat) : run 112 (start h) = 90505894181688550134063592352347140862152382712 + 42982481672663264950679761805854356738854080319419220779597824*h ∧ oddSteps 112 (start h) = 75 := by
  obtain ⟨hv, hc⟩ := step111 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step113 (h : Nat) : run 113 (start h) = 45252947090844275067031796176173570431076191356 + 21491240836331632475339880902927178369427040159709610389798912*h ∧ oddSteps 113 (start h) = 75 := by
  obtain ⟨hv, hc⟩ := step112 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step114 (h : Nat) : run 114 (start h) = 22626473545422137533515898088086785215538095678 + 10745620418165816237669940451463589184713520079854805194899456*h ∧ oddSteps 114 (start h) = 75 := by
  obtain ⟨hv, hc⟩ := step113 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step115 (h : Nat) : run 115 (start h) = 11313236772711068766757949044043392607769047839 + 5372810209082908118834970225731794592356760039927402597449728*h ∧ oddSteps 115 (start h) = 75 := by
  obtain ⟨hv, hc⟩ := step114 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step116 (h : Nat) : run 116 (start h) = 16969855159066603150136923566065088911653571759 + 8059215313624362178252455338597691888535140059891103896174592*h ∧ oddSteps 116 (start h) = 76 := by
  obtain ⟨hv, hc⟩ := step115 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step117 (h : Nat) : run 117 (start h) = 25454782738599904725205385349097633367480357639 + 12088822970436543267378683007896537832802710089836655844261888*h ∧ oddSteps 117 (start h) = 77 := by
  obtain ⟨hv, hc⟩ := step116 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step118 (h : Nat) : run 118 (start h) = 38182174107899857087808078023646450051220536459 + 18133234455654814901068024511844806749204065134754983766392832*h ∧ oddSteps 118 (start h) = 78 := by
  obtain ⟨hv, hc⟩ := step117 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step119 (h : Nat) : run 119 (start h) = 57273261161849785631712117035469675076830804689 + 27199851683482222351602036767767210123806097702132475649589248*h ∧ oddSteps 119 (start h) = 79 := by
  obtain ⟨hv, hc⟩ := step118 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step120 (h : Nat) : run 120 (start h) = 85909891742774678447568175553204512615246207034 + 40799777525223333527403055151650815185709146553198713474383872*h ∧ oddSteps 120 (start h) = 80 := by
  obtain ⟨hv, hc⟩ := step119 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step121 (h : Nat) : run 121 (start h) = 42954945871387339223784087776602256307623103517 + 20399888762611666763701527575825407592854573276599356737191936*h ∧ oddSteps 121 (start h) = 80 := by
  obtain ⟨hv, hc⟩ := step120 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step122 (h : Nat) : run 122 (start h) = 64432418807081008835676131664903384461434655276 + 30599833143917500145552291363738111389281859914899035105787904*h ∧ oddSteps 122 (start h) = 81 := by
  obtain ⟨hv, hc⟩ := step121 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step123 (h : Nat) : run 123 (start h) = 32216209403540504417838065832451692230717327638 + 15299916571958750072776145681869055694640929957449517552893952*h ∧ oddSteps 123 (start h) = 81 := by
  obtain ⟨hv, hc⟩ := step122 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step124 (h : Nat) : run 124 (start h) = 16108104701770252208919032916225846115358663819 + 7649958285979375036388072840934527847320464978724758776446976*h ∧ oddSteps 124 (start h) = 81 := by
  obtain ⟨hv, hc⟩ := step123 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step125 (h : Nat) : run 125 (start h) = 24162157052655378313378549374338769173037995729 + 11474937428969062554582109261401791770980697468087138164670464*h ∧ oddSteps 125 (start h) = 82 := by
  obtain ⟨hv, hc⟩ := step124 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step126 (h : Nat) : run 126 (start h) = 36243235578983067470067824061508153759556993594 + 17212406143453593831873163892102687656471046202130707247005696*h ∧ oddSteps 126 (start h) = 83 := by
  obtain ⟨hv, hc⟩ := step125 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step127 (h : Nat) : run 127 (start h) = 18121617789491533735033912030754076879778496797 + 8606203071726796915936581946051343828235523101065353623502848*h ∧ oddSteps 127 (start h) = 83 := by
  obtain ⟨hv, hc⟩ := step126 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step128 (h : Nat) : run 128 (start h) = 27182426684237300602550868046131115319667745196 + 12909304607590195373904872919077015742353284651598030435254272*h ∧ oddSteps 128 (start h) = 84 := by
  obtain ⟨hv, hc⟩ := step127 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step129 (h : Nat) : run 129 (start h) = 13591213342118650301275434023065557659833872598 + 6454652303795097686952436459538507871176642325799015217627136*h ∧ oddSteps 129 (start h) = 84 := by
  obtain ⟨hv, hc⟩ := step128 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step130 (h : Nat) : run 130 (start h) = 6795606671059325150637717011532778829916936299 + 3227326151897548843476218229769253935588321162899507608813568*h ∧ oddSteps 130 (start h) = 84 := by
  obtain ⟨hv, hc⟩ := step129 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step131 (h : Nat) : run 131 (start h) = 10193410006588987725956575517299168244875404449 + 4840989227846323265214327344653880903382481744349261413220352*h ∧ oddSteps 131 (start h) = 85 := by
  obtain ⟨hv, hc⟩ := step130 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step132 (h : Nat) : run 132 (start h) = 15290115009883481588934863275948752367313106674 + 7261483841769484897821491016980821355073722616523892119830528*h ∧ oddSteps 132 (start h) = 86 := by
  obtain ⟨hv, hc⟩ := step131 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step133 (h : Nat) : run 133 (start h) = 7645057504941740794467431637974376183656553337 + 3630741920884742448910745508490410677536861308261946059915264*h ∧ oddSteps 133 (start h) = 86 := by
  obtain ⟨hv, hc⟩ := step132 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step134 (h : Nat) : run 134 (start h) = 11467586257412611191701147456961564275484830006 + 5446112881327113673366118262735616016305291962392919089872896*h ∧ oddSteps 134 (start h) = 87 := by
  obtain ⟨hv, hc⟩ := step133 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step135 (h : Nat) : run 135 (start h) = 5733793128706305595850573728480782137742415003 + 2723056440663556836683059131367808008152645981196459544936448*h ∧ oddSteps 135 (start h) = 87 := by
  obtain ⟨hv, hc⟩ := step134 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step136 (h : Nat) : run 136 (start h) = 8600689693059458393775860592721173206613622505 + 4084584660995335255024588697051712012228968971794689317404672*h ∧ oddSteps 136 (start h) = 88 := by
  obtain ⟨hv, hc⟩ := step135 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step137 (h : Nat) : run 137 (start h) = 12901034539589187590663790889081759809920433758 + 6126876991493002882536883045577568018343453457692033976107008*h ∧ oddSteps 137 (start h) = 89 := by
  obtain ⟨hv, hc⟩ := step136 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step138 (h : Nat) : run 138 (start h) = 6450517269794593795331895444540879904960216879 + 3063438495746501441268441522788784009171726728846016988053504*h ∧ oddSteps 138 (start h) = 89 := by
  obtain ⟨hv, hc⟩ := step137 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step139 (h : Nat) : run 139 (start h) = 9675775904691890692997843166811319857440325319 + 4595157743619752161902662284183176013757590093269025482080256*h ∧ oddSteps 139 (start h) = 90 := by
  obtain ⟨hv, hc⟩ := step138 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step140 (h : Nat) : run 140 (start h) = 14513663857037836039496764750216979786160487979 + 6892736615429628242853993426274764020636385139903538223120384*h ∧ oddSteps 140 (start h) = 91 := by
  obtain ⟨hv, hc⟩ := step139 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step141 (h : Nat) : run 141 (start h) = 21770495785556754059245147125325469679240731969 + 10339104923144442364280990139412146030954577709855307334680576*h ∧ oddSteps 141 (start h) = 92 := by
  obtain ⟨hv, hc⟩ := step140 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step142 (h : Nat) : run 142 (start h) = 32655743678335131088867720687988204518861097954 + 15508657384716663546421485209118219046431866564782961002020864*h ∧ oddSteps 142 (start h) = 93 := by
  obtain ⟨hv, hc⟩ := step141 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step143 (h : Nat) : run 143 (start h) = 16327871839167565544433860343994102259430548977 + 7754328692358331773210742604559109523215933282391480501010432*h ∧ oddSteps 143 (start h) = 93 := by
  obtain ⟨hv, hc⟩ := step142 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step144 (h : Nat) : run 144 (start h) = 24491807758751348316650790515991153389145823466 + 11631493038537497659816113906838664284823899923587220751515648*h ∧ oddSteps 144 (start h) = 94 := by
  obtain ⟨hv, hc⟩ := step143 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step145 (h : Nat) : run 145 (start h) = 12245903879375674158325395257995576694572911733 + 5815746519268748829908056953419332142411949961793610375757824*h ∧ oddSteps 145 (start h) = 94 := by
  obtain ⟨hv, hc⟩ := step144 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step146 (h : Nat) : run 146 (start h) = 18368855819063511237488092886993365041859367600 + 8723619778903123244862085430128998213617924942690415563636736*h ∧ oddSteps 146 (start h) = 95 := by
  obtain ⟨hv, hc⟩ := step145 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step147 (h : Nat) : run 147 (start h) = 9184427909531755618744046443496682520929683800 + 4361809889451561622431042715064499106808962471345207781818368*h ∧ oddSteps 147 (start h) = 95 := by
  obtain ⟨hv, hc⟩ := step146 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step148 (h : Nat) : run 148 (start h) = 4592213954765877809372023221748341260464841900 + 2180904944725780811215521357532249553404481235672603890909184*h ∧ oddSteps 148 (start h) = 95 := by
  obtain ⟨hv, hc⟩ := step147 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step149 (h : Nat) : run 149 (start h) = 2296106977382938904686011610874170630232420950 + 1090452472362890405607760678766124776702240617836301945454592*h ∧ oddSteps 149 (start h) = 95 := by
  obtain ⟨hv, hc⟩ := step148 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step150 (h : Nat) : run 150 (start h) = 1148053488691469452343005805437085315116210475 + 545226236181445202803880339383062388351120308918150972727296*h ∧ oddSteps 150 (start h) = 95 := by
  obtain ⟨hv, hc⟩ := step149 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step151 (h : Nat) : run 151 (start h) = 1722080233037204178514508708155627972674315713 + 817839354272167804205820509074593582526680463377226459090944*h ∧ oddSteps 151 (start h) = 96 := by
  obtain ⟨hv, hc⟩ := step150 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step152 (h : Nat) : run 152 (start h) = 2583120349555806267771763062233441959011473570 + 1226759031408251706308730763611890373790020695065839688636416*h ∧ oddSteps 152 (start h) = 97 := by
  obtain ⟨hv, hc⟩ := step151 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step153 (h : Nat) : run 153 (start h) = 1291560174777903133885881531116720979505736785 + 613379515704125853154365381805945186895010347532919844318208*h ∧ oddSteps 153 (start h) = 97 := by
  obtain ⟨hv, hc⟩ := step152 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step154 (h : Nat) : run 154 (start h) = 1937340262166854700828822296675081469258605178 + 920069273556188779731548072708917780342515521299379766477312*h ∧ oddSteps 154 (start h) = 98 := by
  obtain ⟨hv, hc⟩ := step153 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step155 (h : Nat) : run 155 (start h) = 968670131083427350414411148337540734629302589 + 460034636778094389865774036354458890171257760649689883238656*h ∧ oddSteps 155 (start h) = 98 := by
  obtain ⟨hv, hc⟩ := step154 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step156 (h : Nat) : run 156 (start h) = 1453005196625141025621616722506311101943953884 + 690051955167141584798661054531688335256886640974534824857984*h ∧ oddSteps 156 (start h) = 99 := by
  obtain ⟨hv, hc⟩ := step155 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step157 (h : Nat) : run 157 (start h) = 726502598312570512810808361253155550971976942 + 345025977583570792399330527265844167628443320487267412428992*h ∧ oddSteps 157 (start h) = 99 := by
  obtain ⟨hv, hc⟩ := step156 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step158 (h : Nat) : run 158 (start h) = 363251299156285256405404180626577775485988471 + 172512988791785396199665263632922083814221660243633706214496*h ∧ oddSteps 158 (start h) = 99 := by
  obtain ⟨hv, hc⟩ := step157 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step159 (h : Nat) : run 159 (start h) = 544876948734427884608106270939866663228982707 + 258769483187678094299497895449383125721332490365450559321744*h ∧ oddSteps 159 (start h) = 100 := by
  obtain ⟨hv, hc⟩ := step158 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step160 (h : Nat) : run 160 (start h) = 817315423101641826912159406409799994843474061 + 388154224781517141449246843174074688581998735548175838982616*h ∧ oddSteps 160 (start h) = 101 := by
  obtain ⟨hv, hc⟩ := step159 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step161 (h : Nat) : run 161 (start h) = 1225973134652462740368239109614699992265211092 + 582231337172275712173870264761112032872998103322263758473924*h ∧ oddSteps 161 (start h) = 102 := by
  obtain ⟨hv, hc⟩ := step160 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step162 (h : Nat) : run 162 (start h) = 612986567326231370184119554807349996132605546 + 291115668586137856086935132380556016436499051661131879236962*h ∧ oddSteps 162 (start h) = 102 := by
  obtain ⟨hv, hc⟩ := step161 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

private theorem step163 (h : Nat) : run 163 (start h) = 306493283663115685092059777403674998066302773 + 145557834293068928043467566190278008218249525830565939618481*h ∧ oddSteps 163 (start h) = 102 := by
  obtain ⟨hv, hc⟩ := step162 h
  constructor
  · rw [run, hv]
    unfold F
    split <;> omega
  · rw [oddSteps, hc, hv]
    omega

-- Physical word, chronological order (O odd, E even):
-- OOOEOOOEEEEEOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOOEOOEEEEOOOOOOOOEEEOOEEOEEEOEEEEOEEOOEOOOOEOOEOOEEEOOEOOEOOEOOEOOEOEOEEEOOOOOEOEEOOEOEEOOEOEOOEOOOOEOEOEEEEOOEOEOEEOOOEE
theorem trajectory (h : Nat) : run 163 (start h) = target h ∧ oddSteps 163 (start h) = 102 := step163 h

theorem ledger (h : Nat) : 2^163 * run 163 (start h) =
    3^102 * start h + 44342116389240039835010476378745948604557950138033 := by
  rw [(trajectory h).1]
  unfold target start Y
  omega

theorem margin (h : Nat) : start h = target h + 466084604084259547856351113109637537699366066 +
    221349925704788385028067513321072958379649176582336542432591 * h := by
  unfold start Y target
  omega

theorem descent163 (h : Nat) : run 163 (start h) = target h ∧ 0 < target h ∧
    target h < start h ∧ target h % 81 = 20 := by
  refine ⟨(trajectory h).1, ?_, ?_, ?_⟩
  · unfold target
    omega
  · have := margin h
    omega
  · simp [target, Nat.add_mod, Nat.mul_mod]
end B701Descent163
