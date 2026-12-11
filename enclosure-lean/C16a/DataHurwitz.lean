module

public import C16a.CertVerify

/-! # C16a.DataHurwitz
Kernel-verified `Real.pi` brackets and scaled Hurwitz zeta enclosures `N^{p-1} ζ(p, N)`.
-/

@[expose] public section

namespace BrezisGallouetC16a


def piIv58 : ScaledIv := ⟨31415926535897932384626433832795028841971693993751058209698, 31415926535897932384626433832795028841971693993751058209800⟩
def piIv20 : ScaledIv := ⟨314159265358979323796, 314159265358979323878⟩

theorem piIv58_sound : piIv58.contains base58 Real.pi := by
  have hchk : checkPiHalfIv base58 14 15707963267948966192313216916397514420985846996875529104849 15707963267948966192313216916397514420985846996875529104900 = true := by decide +kernel
  exact checkPiHalfIv_sound (k := 14) (by unfold base58; positivity) hchk

theorem piIv20_sound : piIv20.contains base20 Real.pi := by
  have hchk : checkPiHalfIv base20 12 157079632679489661898 157079632679489661939 = true := by decide +kernel
  exact checkPiHalfIv_sound (k := 12) (by unfold base20; positivity) hchk

def hz58Iv_3 : ScaledIv := ⟨5041840273759281104381924028203900122996274067542129662551, 5041840273759281104381924028203900122996274067542130055382⟩
private theorem hz58_3_sound : hz58Iv_3.contains base58 ((120 : ℝ) ^ 2 * hurwitzTail 3 120) := by
  have hchk : checkHurwitzScaledIv base58 3 120 60060 60060 [30030, 30030, 15015, 0, -5005, 0, 5005, 0, -9009, 0, 25025, 0, -98813, 0, 525525, 0, -3620617, 0, 31364905, 0, -333681621, 0, 4276837565, 0, -65000125025, 0, 1155823573905, 0, -23773210490029, 0, 560029682940325] [30030, 30030, 15015, 0, -5005, 0, 5005, 0, -9009, 0, 25025, 0, -98813, 0, 525525, 0, -3620617, 0, 31364905, 0, -333681621, 0, 4276837565, 0, -65000125025, 0, 1155823573905, 0, -23773210490029] hz58Iv_3 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_5 : ScaledIv := ⟨2541956004454477668132184544220175437877285170198026214705, 2541956004454477668132184544220175437877285170198060782462⟩
private theorem hz58_5_sound : hz58Iv_5.contains base58 ((120 : ℝ) ^ 4 * hurwitzTail 5 120) := by
  have hchk : checkHurwitzScaledIv base58 5 120 840 840 [210, 420, 350, 0, -245, 0, 420, 0, -1155, 0, 4550, 0, -24185, 0, 166600, 0, -1443183, 0, 15353450, 0, -196786597, 0, 2990795500, 0, -53181920475, 0, 1093856342670, 0, -25768165216465, 0, 689267302080400] [210, 420, 350, 0, -245, 0, 420, 0, -1155, 0, 4550, 0, -24185, 0, 166600, 0, -1443183, 0, 15353450, 0, -196786597, 0, 2990795500, 0, -53181920475, 0, 1093856342670, 0, -25768165216465] hz58Iv_5 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_7 : ScaledIv := ⟨1708738392174348010532951550013658442800606178112573431418, 1708738392174348010532951550013658442800606178113944618525⟩
private theorem hz58_7_sound : hz58Iv_7.contains base58 ((120 : ℝ) ^ 6 * hurwitzTail 7 120) := by
  have hchk : checkHurwitzScaledIv base58 7 120 180 180 [30, 90, 105, 0, -126, 0, 330, 0, -1287, 0, 6825, 0, -46988, 0, 406980, 0, -4329549, 0, 55491755, 0, -843371130, 0, 14996703150, 0, -308455138755, 0, 7266331419165, 0, -194365589061336, 0, 5858772067683400] [30, 90, 105, 0, -126, 0, 330, 0, -1287, 0, 6825, 0, -46988, 0, 406980, 0, -4329549, 0, 55491755, 0, -843371130, 0, 14996703150, 0, -308455138755, 0, 7266331419165, 0, -194365589061336] hz58Iv_7 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_9 : ScaledIv := ⟨1292187433707298102620751190710048600905736061827116518464, 1292187433707298102620751190710048600905736061859731182848⟩
private theorem hz58_9_sound : hz58Iv_9.contains base58 ((120 : ℝ) ^ 8 * hurwitzTail 9 120) := by
  have hchk : checkHurwitzScaledIv base58 9 120 1680 1680 [210, 840, 1260, 0, -2310, 0, 8580, 0, -45045, 0, 309400, 0, -2678316, 0, 28488600, 0, -365125299, 0, 5549175500, 0, -98674422210, 0, 2029553826300, 0, -47810546507025, 0, 1278874329773040, 0, -38549175163831640, 0, 1300647399025714800] [210, 840, 1260, 0, -2310, 0, 8580, 0, -45045, 0, 309400, 0, -2678316, 0, 28488600, 0, -365125299, 0, 5549175500, 0, -98674422210, 0, 2029553826300, 0, -47810546507025, 0, 1278874329773040, 0, -38549175163831640] hz58Iv_9 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_11 : ScaledIv := ⟨1042303125843644985118240264454930490203000186875507099889, 1042303125843644985118240264454930490203000187412561906514⟩
private theorem hz58_11_sound : hz58Iv_11.contains base58 ((120 : ℝ) ^ 10 * hurwitzTail 11 120) := by
  have hchk : checkHurwitzScaledIv base58 11 120 420 420 [42, 210, 385, 0, -1001, 0, 5005, 0, -34034, 0, 293930, 0, -3124702, 0, 40042310, 0, -608542165, 0, 10820892225, 0, -222565641207, 0, 5243014051275, 0, -140244269753940, 0, 4227390145638660, 0, -142631948106177068, 0, 5354331792655859260] [42, 210, 385, 0, -1001, 0, 5005, 0, -34034, 0, 293930, 0, -3124702, 0, 40042310, 0, -608542165, 0, 10820892225, 0, -222565641207, 0, 5243014051275, 0, -140244269753940, 0, 4227390145638660, 0, -142631948106177068] hz58Iv_11 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_13 : ScaledIv := ⟨875752132042706814314603116851586091232968783366484113658, 875752132042706814314603116851586091232968790038983226091⟩
private theorem hz58_13_sound : hz58Iv_13.contains base58 ((120 : ℝ) ^ 12 * hurwitzTail 13 120) := by
  have hchk : checkHurwitzScaledIv base58 13 120 27720 3960 [2310, 13860, 30030, 0, -105105, 0, 680680, 0, -5819814, 0, 61725300, 0, -790549606, 0, 12012693000, 0, -213598299915, 0, 4393282243350, 0, -103493023161255, 0, 2768311419073200, 0, -83445340503594300, 0, 2815441836995347560, 0, -105690273546677207388, 0, 4390552069977804593200] [330, 1980, 4290, 0, -15015, 0, 97240, 0, -831402, 0, 8817900, 0, -112935658, 0, 1716099000, 0, -30514042845, 0, 627611749050, 0, -14784717594465, 0, 395473059867600, 0, -11920762929084900, 0, 402205976713621080, 0, -15098610506668172484] hz58Iv_13 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_15 : ScaledIv := ⟨756820163385606452362066381696155665397194698022791827757, 756820163385606452362066381696155665404419363658637585374⟩
private theorem hz58_15_sound : hz58Iv_15.contains base58 ((120 : ℝ) ^ 14 * hurwitzTail 15 120) := by
  have hchk : checkHurwitzScaledIv base58 15 120 1092 1092 [78, 546, 1365, 0, -6188, 0, 50388, 0, -529074, 0, 6760390, 0, -102668780, 0, 1825305300, 0, -37541519379, 0, 884362010025, 0, -23655548151144, 0, 713049910973400, 0, -24058267002334980, 0, 903135238620585516] [78, 546, 1365, 0, -6188, 0, 50388, 0, -529074, 0, 6760390, 0, -102668780, 0, 1825305300, 0, -37541519379, 0, 884362010025, 0, -23655548151144, 0, 713049910973400, 0, -24058267002334980] hz58Iv_15 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_17 : ScaledIv := ⟨667650073813788479492187798136169897190715096657634385747, 667650073813788479492187798136169897240083645169247062713⟩
private theorem hz58_17_sound : hz58Iv_17.contains base58 ((120 : ℝ) ^ 16 * hurwitzTail 17 120) := by
  have hchk : checkHurwitzScaledIv base58 17 120 3360 3360 [210, 1680, 4760, 0, -27132, 0, 271320, 0, -3432198, 0, 52003000, 0, -924019020, 0, 19001896200, 0, -447610423365, 0, 11972901058800, 0, -360898747434120, 0, 12176698479699600, 0, -457107073044364620, 0, 18988997324843080080] [210, 1680, 4760, 0, -27132, 0, 271320, 0, -3432198, 0, 52003000, 0, -924019020, 0, 19001896200, 0, -447610423365, 0, 11972901058800, 0, -360898747434120, 0, 12176698479699600, 0, -457107073044364620] hz58Iv_17 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_19 : ScaledIv := ⟨598321225208805061676770814276918286768674981305005329608, 598321225208805061676770814276950079631693197647010769187⟩
private theorem hz58_19_sound : hz58Iv_19.contains base58 ((120 : ℝ) ^ 18 * hurwitzTail 19 120) := by
  have hchk : checkHurwitzScaledIv base58 19 120 612 612 [34, 306, 969, 0, -6783, 0, 81719, 0, -1225785, 0, 21729825, 0, -446609193, 0, 10518906825, 0, -281355123258, 0, 8480804916650, 0, -286141149751338, 0, 10741587587449290] [34, 306, 969, 0, -6783, 0, 81719, 0, -1225785, 0, 21729825, 0, -446609193, 0, 10518906825, 0, -281355123258, 0, 8480804916650, 0, -286141149751338] hz58Iv_19 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_21 : ScaledIv := ⟨542881233424481663340349351732836071109821918159592001637, 542881233424481663340349351732973282413374220267194425039⟩
private theorem hz58_21_sound : hz58Iv_21.contains base58 ((120 : ℝ) ^ 20 * hurwitzTail 21 120) := by
  have hchk : checkHurwitzScaledIv base58 21 120 2280 2280 [114, 1140, 3990, 0, -33649, 0, 480700, 0, -8436285, 0, 172986450, 0, -4072024995, 0, 108901623600, 0, -3282476438010, 0, 110749334793900, 0, -4157462587563558, 0, 172707878857027800] [114, 1140, 3990, 0, -33649, 0, 480700, 0, -8436285, 0, 172986450, 0, -4072024995, 0, 108901623600, 0, -3282476438010, 0, 110749334793900, 0, -4157462587563558] hz58Iv_21 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_23 : ScaledIv := ⟨497542216483583696328293971848159328527259775248538328978, 497542216483583696328294030374325840871064742435743228312⟩
private theorem hz58_23_sound : hz58Iv_23.contains base58 ((120 : ℝ) ^ 22 * hurwitzTail 23 120) := by
  have hchk : checkHurwitzScaledIv base58 23 120 924 924 [42, 462, 1771, 0, -17710, 0, 296010, 0, -6009003, 0, 141120525, 0, -3771981048, 0, 113678010600, 0, -3835314574938, 0, 143974135232070] [42, 462, 1771, 0, -17710, 0, 296010, 0, -6009003, 0, 141120525, 0, -3771981048, 0, 113678010600, 0, -3835314574938] hz58Iv_23 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_25 : ScaledIv := ⟨459778918676357722234116756406330983682409979194341629552, 459778918676357722234116930288419897167627635330240243496⟩
private theorem hz58_25_sound : hz58Iv_25.contains base58 ((120 : ℝ) ^ 24 * hurwitzTail 25 120) := by
  have hchk : checkHurwitzScaledIv base58 25 120 336 48 [14, 168, 700, 0, -8190, 0, 158340, 0, -3681405, 0, 98170800, 0, -2956954840, 0, 99749084400, 0, -3744358498062, 0, 155545179038600] [2, 24, 100, 0, -1170, 0, 22620, 0, -525915, 0, 14024400, 0, -422422120, 0, 14249869200, 0, -534908356866] hz58Iv_25 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_27 : ScaledIv := ⟨427843085075321602844237250513087659420511691506966617465, 427843085075321602896956235845059991609631403290588882221⟩
private theorem hz58_27_sound : hz58Iv_27.contains base58 ((120 : ℝ) ^ 26 * hurwitzTail 27 120) := by
  have hchk : checkHurwitzScaledIv base58 27 120 260 260 [10, 130, 585, 0, -7917, 0, 175305, 0, -4628052, 0, 139075300, 0, -4688885532, 0, 175985884620] [10, 130, 585, 0, -7917, 0, 175305, 0, -4628052, 0, 139075300, 0, -4688885532] hz58Iv_27 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_29 : ScaledIv := ⟨400485961258178272030671595925213591869905641095669715964, 400485961258178272145035532359650926248419301578659814103⟩
private theorem hz58_29_sound : hz58Iv_29.contains base58 ((120 : ℝ) ^ 28 * hurwitzTail 29 120) := by
  have hchk : checkHurwitzScaledIv base58 29 120 840 840 [30, 420, 2030, 0, -31465, 0, 791120, 0, -23535820, 0, 791659400, 0, -29696275036, 0, 1233405345200] [30, 420, 2030, 0, -31465, 0, 791120, 0, -23535820, 0, 791659400, 0, -29696275036] hz58Iv_29 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_31 : ScaledIv := ⟨376791793141702059801168838591678097850937357110196616366, 376791793141727988192772504195844411703274681479223469777⟩
private theorem hz58_31_sound : hz58Iv_31.contains base58 ((120 : ℝ) ^ 30 * hurwitzTail 31 120) := by
  have hchk : checkHurwitzScaledIv base58 31 120 180 180 [6, 90, 465, 0, -8184, 0, 231880, 0, -7721604, 0, 288975180] [6, 90, 465, 0, -8184, 0, 231880, 0, -7721604] hz58Iv_31 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_33 : ScaledIv := ⟨356073764378173149607745163180155464106081390032007315955, 356073764378216015093864126477365902329703579513059775218⟩
private theorem hz58_33_sound : hz58Iv_33.contains base58 ((120 : ℝ) ^ 32 * hurwitzTail 33 120) := by
  have hchk : checkHurwitzScaledIv base58 33 120 480 480 [15, 240, 1320, 0, -26180, 0, 830280, 0, -30761874, 0, 1273976600] [15, 240, 1320, 0, -26180, 0, 830280, 0, -30761874] hz58Iv_33 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_35 : ScaledIv := ⟨337806654099718591140159767610748002904865649963689179373, 337806661751300113345235213426934559832163318002097958527⟩
private theorem hz58_35_sound : hz58Iv_35.contains base58 ((120 : ℝ) ^ 34 * hurwitzTail 35 120) := by
  have hchk : checkHurwitzScaledIv base58 35 120 204 204 [6, 102, 595, 0, -13209, 0, 466089] [6, 102, 595, 0, -13209] hz58Iv_35 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_37 : ScaledIv := ⟨321581975389017489711934156378600823045267489711934156376, 321581985348218836074095847758399198728416835412720186385⟩
private theorem hz58_37_sound : hz58Iv_37.contains base58 ((120 : ℝ) ^ 36 * hurwitzTail 37 120) := by
  have hchk : checkHurwitzScaledIv base58 37 120 2520 360 [70, 1260, 7770, 0, -191919, 0, 7493980] [10, 180, 1110, 0, -27417] hz58Iv_37 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58Iv_39 : ScaledIv := ⟨307077221833035520901017977041368854234351310374702187566, 307077234625580066797222823863499626982408009048684812170⟩
private theorem hz58_39_sound : hz58Iv_39.contains base58 ((120 : ℝ) ^ 38 * hurwitzTail 39 120) := by
  have hchk : checkHurwitzScaledIv base58 39 120 228 228 [6, 114, 741, 0, -20254, 0, 870922] [6, 114, 741, 0, -20254] hz58Iv_39 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base58; positivity) hchk

def hz58List : List ScaledIv := [hz58Iv_3, hz58Iv_5, hz58Iv_7, hz58Iv_9, hz58Iv_11, hz58Iv_13, hz58Iv_15, hz58Iv_17, hz58Iv_19, hz58Iv_21, hz58Iv_23, hz58Iv_25, hz58Iv_27, hz58Iv_29, hz58Iv_31, hz58Iv_33, hz58Iv_35, hz58Iv_37, hz58Iv_39]

theorem hz58List_sound : ∀ j < hz58List.length, (hz58List.getD j ⟨0, 0⟩).contains base58 ((120 : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) 120) := by
  intro j hj
  match j with
  | 0 => exact hz58_3_sound
  | 1 => exact hz58_5_sound
  | 2 => exact hz58_7_sound
  | 3 => exact hz58_9_sound
  | 4 => exact hz58_11_sound
  | 5 => exact hz58_13_sound
  | 6 => exact hz58_15_sound
  | 7 => exact hz58_17_sound
  | 8 => exact hz58_19_sound
  | 9 => exact hz58_21_sound
  | 10 => exact hz58_23_sound
  | 11 => exact hz58_25_sound
  | 12 => exact hz58_27_sound
  | 13 => exact hz58_29_sound
  | 14 => exact hz58_31_sound
  | 15 => exact hz58_33_sound
  | 16 => exact hz58_35_sound
  | 17 => exact hz58_37_sound
  | 18 => exact hz58_39_sound
  | j + 19 => simp [hz58List] at hj

def hz20Iv_3 : ScaledIv := ⟨52562448046293091342, 52562448046293091881⟩
private theorem hz20_3_sound : hz20Iv_3.contains base20 ((20 : ℝ) ^ 2 * hurwitzTail 3 20) := by
  have hchk : checkHurwitzScaledIv base20 3 20 420 420 [210, 210, 105, 0, -35, 0, 35, 0, -63, 0, 175, 0, -691, 0, 3675] [210, 210, 105, 0, -35, 0, 35, 0, -63, 0, 175, 0, -691] hz20Iv_3 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20Iv_5 : ScaledIv := ⟨27603985150931100462, 27603985150931112572⟩
private theorem hz20_5_sound : hz20Iv_5.contains base20 ((20 : ℝ) ^ 4 * hurwitzTail 5 20) := by
  have hchk : checkHurwitzScaledIv base20 5 20 24 24 [6, 12, 10, 0, -7, 0, 12, 0, -33, 0, 130, 0, -691, 0, 4760] [6, 12, 10, 0, -7, 0, 12, 0, -33, 0, 130, 0, -691] hz20Iv_5 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20Iv_7 : ScaledIv := ⟨19312065337017552623, 19312065337017690629⟩
private theorem hz20_7_sound : hz20Iv_7.contains base20 ((20 : ℝ) ^ 6 * hurwitzTail 7 20) := by
  have hchk : checkHurwitzScaledIv base20 7 20 180 180 [30, 90, 105, 0, -126, 0, 330, 0, -1287, 0, 6825, 0, -46988, 0, 406980] [30, 90, 105, 0, -126, 0, 330, 0, -1287, 0, 6825, 0, -46988] hz20Iv_7 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20Iv_9 : ScaledIv := ⟨15186648501933966993, 15186648501935002000⟩
private theorem hz20_9_sound : hz20Iv_9.contains base20 ((20 : ℝ) ^ 8 * hurwitzTail 9 20) := by
  have hchk : checkHurwitzScaledIv base20 9 20 1680 1680 [210, 840, 1260, 0, -2310, 0, 8580, 0, -45045, 0, 309400, 0, -2678316, 0, 28488600] [210, 840, 1260, 0, -2310, 0, 8580, 0, -45045, 0, 309400, 0, -2678316] hz20Iv_9 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20Iv_11 : ScaledIv := ⟨12727695393241216630, 12727695393247035657⟩
private theorem hz20_11_sound : hz20Iv_11.contains base20 ((20 : ℝ) ^ 10 * hurwitzTail 11 20) := by
  have hchk : checkHurwitzScaledIv base20 11 20 60 60 [6, 30, 55, 0, -143, 0, 715, 0, -4862, 0, 41990, 0, -446386, 0, 5720330] [6, 30, 55, 0, -143, 0, 715, 0, -4862, 0, 41990, 0, -446386] hz20Iv_11 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20Iv_13 : ScaledIv := ⟨11101834443987632314, 11101834444014082414⟩
private theorem hz20_13_sound : hz20Iv_13.contains base20 ((20 : ℝ) ^ 12 * hurwitzTail 13 20) := by
  have hchk : checkHurwitzScaledIv base20 13 20 3960 3960 [330, 1980, 4290, 0, -15015, 0, 97240, 0, -831402, 0, 8817900, 0, -112935658, 0, 1716099000] [330, 1980, 4290, 0, -15015, 0, 97240, 0, -831402, 0, 8817900, 0, -112935658] hz20Iv_13 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20Iv_15 : ScaledIv := ⟨9951885739988607216, 9951885740090629011⟩
private theorem hz20_15_sound : hz20Iv_15.contains base20 ((20 : ℝ) ^ 14 * hurwitzTail 15 20) := by
  have hchk : checkHurwitzScaledIv base20 15 20 1092 1092 [78, 546, 1365, 0, -6188, 0, 50388, 0, -529074, 0, 6760390, 0, -102668780, 0, 1825305300] [78, 546, 1365, 0, -6188, 0, 50388, 0, -529074, 0, 6760390, 0, -102668780] hz20Iv_15 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20Iv_17 : ScaledIv := ⟨9099242117785506329, 9099242118130680054⟩
private theorem hz20_17_sound : hz20Iv_17.contains base20 ((20 : ℝ) ^ 16 * hurwitzTail 17 20) := by
  have hchk : checkHurwitzScaledIv base20 17 20 1680 1680 [105, 840, 2380, 0, -13566, 0, 135660, 0, -1716099, 0, 26001500, 0, -462009510, 0, 9500948100] [105, 840, 2380, 0, -13566, 0, 135660, 0, -1716099, 0, 26001500, 0, -462009510] hz20Iv_17 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20Iv_19 : ScaledIv := ⟨8444662947739577226, 8444662948788634622⟩
private theorem hz20_19_sound : hz20Iv_19.contains base20 ((20 : ℝ) ^ 18 * hurwitzTail 19 20) := by
  have hchk : checkHurwitzScaledIv base20 19 20 36 36 [2, 18, 57, 0, -399, 0, 4807, 0, -72105, 0, 1278225, 0, -26271129, 0, 618759225] [2, 18, 57, 0, -399, 0, 4807, 0, -72105, 0, 1278225, 0, -26271129] hz20Iv_19 = true := by decide +kernel
  exact checkHurwitzScaledIv_sound (by unfold base20; positivity) hchk

def hz20List : List ScaledIv := [hz20Iv_3, hz20Iv_5, hz20Iv_7, hz20Iv_9, hz20Iv_11, hz20Iv_13, hz20Iv_15, hz20Iv_17, hz20Iv_19]

theorem hz20List_sound : ∀ j < hz20List.length, (hz20List.getD j ⟨0, 0⟩).contains base20 ((20 : ℝ) ^ (2 * j + 2) * hurwitzTail (2 * j + 3) 20) := by
  intro j hj
  match j with
  | 0 => exact hz20_3_sound
  | 1 => exact hz20_5_sound
  | 2 => exact hz20_7_sound
  | 3 => exact hz20_9_sound
  | 4 => exact hz20_11_sound
  | 5 => exact hz20_13_sound
  | 6 => exact hz20_15_sound
  | 7 => exact hz20_17_sound
  | 8 => exact hz20_19_sound
  | j + 9 => simp [hz20List] at hj

end BrezisGallouetC16a
