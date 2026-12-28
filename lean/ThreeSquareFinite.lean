import ThreeSquareSound
import ThreeSquareSheet1
import ThreeSquareSheet2
import ThreeSquareSheet3
import ThreeSquareSheet4
import ThreeSquareSheet5
import ThreeSquareSheet6
import ThreeSquareSheet7
import ThreeSquareSheet8
import ThreeSquareSheet9
import ThreeSquareSheet10
import ThreeSquareSheet11
import ThreeSquareSheet12
import ThreeSquareSheet13
import ThreeSquareSheet14
import ThreeSquareSheet15

/-!
The 351 certificates are indexed by i+j(j−1)/2 for 0 ≤ i < j < 27.
Each covers all 64,200 rows at once. Masked positions outside the selected
pair impose no inequalities. The route proofs identify the prices of the
two single deletions and the corresponding double deletion.
-/
namespace FP.Three.Net
open Descent
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem oneChecked (i : ℕ) (hi : i < 27) : mixedCheck i (hints i) := by
  interval_cases i
  · exact lane0
  · exact lane1
  · exact lane2
  · exact lane3
  · exact lane4
  · exact lane5
  · exact lane6
  · exact lane7
  · exact lane8
  · exact lane9
  · exact lane10
  · exact lane11
  · exact lane12
  · exact lane13
  · exact lane14
  · exact lane15
  · exact lane16
  · exact lane17
  · exact lane18
  · exact lane19
  · exact lane20
  · exact lane21
  · exact lane22
  · exact lane23
  · exact lane24
  · exact lane25
  · exact lane26

private theorem row1 (i : ℕ) (hi : i < 1) :
    ∃ u, finiteCheck i 1 (hints i) (hints 1) u := by
  interval_cases i
  · exact ⟨_,square0⟩

private theorem row2 (i : ℕ) (hi : i < 2) :
    ∃ u, finiteCheck i 2 (hints i) (hints 2) u := by
  interval_cases i
  · exact ⟨_,square1⟩
  · exact ⟨_,square2⟩

private theorem row3 (i : ℕ) (hi : i < 3) :
    ∃ u, finiteCheck i 3 (hints i) (hints 3) u := by
  interval_cases i
  · exact ⟨_,square3⟩
  · exact ⟨_,square4⟩
  · exact ⟨_,square5⟩

private theorem row4 (i : ℕ) (hi : i < 4) :
    ∃ u, finiteCheck i 4 (hints i) (hints 4) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 4 _ cache0_eq cache4_eq square6⟩
  · exact ⟨_,finite_of_packed 1 4 _ cache1_eq cache4_eq square7⟩
  · exact ⟨_,finite_of_packed 2 4 _ cache2_eq cache4_eq square8⟩
  · exact ⟨_,finite_of_packed 3 4 _ cache3_eq cache4_eq square9⟩

private theorem row5 (i : ℕ) (hi : i < 5) :
    ∃ u, finiteCheck i 5 (hints i) (hints 5) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 5 _ cache0_eq cache5_eq square10⟩
  · exact ⟨_,finite_of_packed 1 5 _ cache1_eq cache5_eq square11⟩
  · exact ⟨_,finite_of_packed 2 5 _ cache2_eq cache5_eq square12⟩
  · exact ⟨_,finite_of_packed 3 5 _ cache3_eq cache5_eq square13⟩
  · exact ⟨_,finite_of_packed 4 5 _ cache4_eq cache5_eq square14⟩

private theorem row6 (i : ℕ) (hi : i < 6) :
    ∃ u, finiteCheck i 6 (hints i) (hints 6) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 6 _ cache0_eq cache6_eq square15⟩
  · exact ⟨_,finite_of_packed 1 6 _ cache1_eq cache6_eq square16⟩
  · exact ⟨_,finite_of_packed 2 6 _ cache2_eq cache6_eq square17⟩
  · exact ⟨_,finite_of_packed 3 6 _ cache3_eq cache6_eq square18⟩
  · exact ⟨_,finite_of_packed 4 6 _ cache4_eq cache6_eq square19⟩
  · exact ⟨_,finite_of_packed 5 6 _ cache5_eq cache6_eq square20⟩

private theorem row7 (i : ℕ) (hi : i < 7) :
    ∃ u, finiteCheck i 7 (hints i) (hints 7) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 7 _ cache0_eq cache7_eq square21⟩
  · exact ⟨_,finite_of_packed 1 7 _ cache1_eq cache7_eq square22⟩
  · exact ⟨_,finite_of_packed 2 7 _ cache2_eq cache7_eq square23⟩
  · exact ⟨_,finite_of_packed 3 7 _ cache3_eq cache7_eq square24⟩
  · exact ⟨_,finite_of_packed 4 7 _ cache4_eq cache7_eq square25⟩
  · exact ⟨_,finite_of_packed 5 7 _ cache5_eq cache7_eq square26⟩
  · exact ⟨_,finite_of_packed 6 7 _ cache6_eq cache7_eq square27⟩

private theorem row8 (i : ℕ) (hi : i < 8) :
    ∃ u, finiteCheck i 8 (hints i) (hints 8) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 8 _ cache0_eq cache8_eq square28⟩
  · exact ⟨_,finite_of_packed 1 8 _ cache1_eq cache8_eq square29⟩
  · exact ⟨_,finite_of_packed 2 8 _ cache2_eq cache8_eq square30⟩
  · exact ⟨_,finite_of_packed 3 8 _ cache3_eq cache8_eq square31⟩
  · exact ⟨_,finite_of_packed 4 8 _ cache4_eq cache8_eq square32⟩
  · exact ⟨_,finite_of_packed 5 8 _ cache5_eq cache8_eq square33⟩
  · exact ⟨_,finite_of_packed 6 8 _ cache6_eq cache8_eq square34⟩
  · exact ⟨_,finite_of_packed 7 8 _ cache7_eq cache8_eq square35⟩

private theorem row9 (i : ℕ) (hi : i < 9) :
    ∃ u, finiteCheck i 9 (hints i) (hints 9) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 9 _ cache0_eq cache9_eq square36⟩
  · exact ⟨_,finite_of_packed 1 9 _ cache1_eq cache9_eq square37⟩
  · exact ⟨_,finite_of_packed 2 9 _ cache2_eq cache9_eq square38⟩
  · exact ⟨_,finite_of_packed 3 9 _ cache3_eq cache9_eq square39⟩
  · exact ⟨_,finite_of_packed 4 9 _ cache4_eq cache9_eq square40⟩
  · exact ⟨_,finite_of_packed 5 9 _ cache5_eq cache9_eq square41⟩
  · exact ⟨_,finite_of_packed 6 9 _ cache6_eq cache9_eq square42⟩
  · exact ⟨_,finite_of_packed 7 9 _ cache7_eq cache9_eq square43⟩
  · exact ⟨_,finite_of_packed 8 9 _ cache8_eq cache9_eq square44⟩

private theorem row10 (i : ℕ) (hi : i < 10) :
    ∃ u, finiteCheck i 10 (hints i) (hints 10) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 10 _ cache0_eq cache10_eq square45⟩
  · exact ⟨_,finite_of_packed 1 10 _ cache1_eq cache10_eq square46⟩
  · exact ⟨_,finite_of_packed 2 10 _ cache2_eq cache10_eq square47⟩
  · exact ⟨_,finite_of_packed 3 10 _ cache3_eq cache10_eq square48⟩
  · exact ⟨_,finite_of_packed 4 10 _ cache4_eq cache10_eq square49⟩
  · exact ⟨_,finite_of_packed 5 10 _ cache5_eq cache10_eq square50⟩
  · exact ⟨_,finite_of_packed 6 10 _ cache6_eq cache10_eq square51⟩
  · exact ⟨_,finite_of_packed 7 10 _ cache7_eq cache10_eq square52⟩
  · exact ⟨_,finite_of_packed 8 10 _ cache8_eq cache10_eq square53⟩
  · exact ⟨_,finite_of_packed 9 10 _ cache9_eq cache10_eq square54⟩

private theorem row11 (i : ℕ) (hi : i < 11) :
    ∃ u, finiteCheck i 11 (hints i) (hints 11) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 11 _ cache0_eq cache11_eq square55⟩
  · exact ⟨_,finite_of_packed 1 11 _ cache1_eq cache11_eq square56⟩
  · exact ⟨_,finite_of_packed 2 11 _ cache2_eq cache11_eq square57⟩
  · exact ⟨_,finite_of_packed 3 11 _ cache3_eq cache11_eq square58⟩
  · exact ⟨_,finite_of_packed 4 11 _ cache4_eq cache11_eq square59⟩
  · exact ⟨_,finite_of_packed 5 11 _ cache5_eq cache11_eq square60⟩
  · exact ⟨_,finite_of_packed 6 11 _ cache6_eq cache11_eq square61⟩
  · exact ⟨_,finite_of_packed 7 11 _ cache7_eq cache11_eq square62⟩
  · exact ⟨_,finite_of_packed 8 11 _ cache8_eq cache11_eq square63⟩
  · exact ⟨_,finite_of_packed 9 11 _ cache9_eq cache11_eq square64⟩
  · exact ⟨_,finite_of_packed 10 11 _ cache10_eq cache11_eq square65⟩

private theorem row12 (i : ℕ) (hi : i < 12) :
    ∃ u, finiteCheck i 12 (hints i) (hints 12) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 12 _ cache0_eq cache12_eq square66⟩
  · exact ⟨_,finite_of_packed 1 12 _ cache1_eq cache12_eq square67⟩
  · exact ⟨_,finite_of_packed 2 12 _ cache2_eq cache12_eq square68⟩
  · exact ⟨_,finite_of_packed 3 12 _ cache3_eq cache12_eq square69⟩
  · exact ⟨_,finite_of_packed 4 12 _ cache4_eq cache12_eq square70⟩
  · exact ⟨_,finite_of_packed 5 12 _ cache5_eq cache12_eq square71⟩
  · exact ⟨_,finite_of_packed 6 12 _ cache6_eq cache12_eq square72⟩
  · exact ⟨_,finite_of_packed 7 12 _ cache7_eq cache12_eq square73⟩
  · exact ⟨_,finite_of_packed 8 12 _ cache8_eq cache12_eq square74⟩
  · exact ⟨_,finite_of_packed 9 12 _ cache9_eq cache12_eq square75⟩
  · exact ⟨_,finite_of_packed 10 12 _ cache10_eq cache12_eq square76⟩
  · exact ⟨_,finite_of_packed 11 12 _ cache11_eq cache12_eq square77⟩

private theorem row13 (i : ℕ) (hi : i < 13) :
    ∃ u, finiteCheck i 13 (hints i) (hints 13) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 13 _ cache0_eq cache13_eq square78⟩
  · exact ⟨_,finite_of_packed 1 13 _ cache1_eq cache13_eq square79⟩
  · exact ⟨_,finite_of_packed 2 13 _ cache2_eq cache13_eq square80⟩
  · exact ⟨_,finite_of_packed 3 13 _ cache3_eq cache13_eq square81⟩
  · exact ⟨_,finite_of_packed 4 13 _ cache4_eq cache13_eq square82⟩
  · exact ⟨_,finite_of_packed 5 13 _ cache5_eq cache13_eq square83⟩
  · exact ⟨_,finite_of_packed 6 13 _ cache6_eq cache13_eq square84⟩
  · exact ⟨_,finite_of_packed 7 13 _ cache7_eq cache13_eq square85⟩
  · exact ⟨_,finite_of_packed 8 13 _ cache8_eq cache13_eq square86⟩
  · exact ⟨_,finite_of_packed 9 13 _ cache9_eq cache13_eq square87⟩
  · exact ⟨_,finite_of_packed 10 13 _ cache10_eq cache13_eq square88⟩
  · exact ⟨_,finite_of_packed 11 13 _ cache11_eq cache13_eq square89⟩
  · exact ⟨_,finite_of_packed 12 13 _ cache12_eq cache13_eq square90⟩

private theorem row14 (i : ℕ) (hi : i < 14) :
    ∃ u, finiteCheck i 14 (hints i) (hints 14) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 14 _ cache0_eq cache14_eq square91⟩
  · exact ⟨_,finite_of_packed 1 14 _ cache1_eq cache14_eq square92⟩
  · exact ⟨_,finite_of_packed 2 14 _ cache2_eq cache14_eq square93⟩
  · exact ⟨_,finite_of_packed 3 14 _ cache3_eq cache14_eq square94⟩
  · exact ⟨_,finite_of_packed 4 14 _ cache4_eq cache14_eq square95⟩
  · exact ⟨_,finite_of_packed 5 14 _ cache5_eq cache14_eq square96⟩
  · exact ⟨_,finite_of_packed 6 14 _ cache6_eq cache14_eq square97⟩
  · exact ⟨_,finite_of_packed 7 14 _ cache7_eq cache14_eq square98⟩
  · exact ⟨_,finite_of_packed 8 14 _ cache8_eq cache14_eq square99⟩
  · exact ⟨_,finite_of_packed 9 14 _ cache9_eq cache14_eq square100⟩
  · exact ⟨_,finite_of_packed 10 14 _ cache10_eq cache14_eq square101⟩
  · exact ⟨_,finite_of_packed 11 14 _ cache11_eq cache14_eq square102⟩
  · exact ⟨_,finite_of_packed 12 14 _ cache12_eq cache14_eq square103⟩
  · exact ⟨_,finite_of_packed 13 14 _ cache13_eq cache14_eq square104⟩

private theorem row15 (i : ℕ) (hi : i < 15) :
    ∃ u, finiteCheck i 15 (hints i) (hints 15) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 15 _ cache0_eq cache15_eq square105⟩
  · exact ⟨_,finite_of_packed 1 15 _ cache1_eq cache15_eq square106⟩
  · exact ⟨_,finite_of_packed 2 15 _ cache2_eq cache15_eq square107⟩
  · exact ⟨_,finite_of_packed 3 15 _ cache3_eq cache15_eq square108⟩
  · exact ⟨_,finite_of_packed 4 15 _ cache4_eq cache15_eq square109⟩
  · exact ⟨_,finite_of_packed 5 15 _ cache5_eq cache15_eq square110⟩
  · exact ⟨_,finite_of_packed 6 15 _ cache6_eq cache15_eq square111⟩
  · exact ⟨_,finite_of_packed 7 15 _ cache7_eq cache15_eq square112⟩
  · exact ⟨_,finite_of_packed 8 15 _ cache8_eq cache15_eq square113⟩
  · exact ⟨_,finite_of_packed 9 15 _ cache9_eq cache15_eq square114⟩
  · exact ⟨_,finite_of_packed 10 15 _ cache10_eq cache15_eq square115⟩
  · exact ⟨_,finite_of_packed 11 15 _ cache11_eq cache15_eq square116⟩
  · exact ⟨_,finite_of_packed 12 15 _ cache12_eq cache15_eq square117⟩
  · exact ⟨_,finite_of_packed 13 15 _ cache13_eq cache15_eq square118⟩
  · exact ⟨_,finite_of_packed 14 15 _ cache14_eq cache15_eq square119⟩

private theorem row16 (i : ℕ) (hi : i < 16) :
    ∃ u, finiteCheck i 16 (hints i) (hints 16) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 16 _ cache0_eq cache16_eq square120⟩
  · exact ⟨_,finite_of_packed 1 16 _ cache1_eq cache16_eq square121⟩
  · exact ⟨_,finite_of_packed 2 16 _ cache2_eq cache16_eq square122⟩
  · exact ⟨_,finite_of_packed 3 16 _ cache3_eq cache16_eq square123⟩
  · exact ⟨_,finite_of_packed 4 16 _ cache4_eq cache16_eq square124⟩
  · exact ⟨_,finite_of_packed 5 16 _ cache5_eq cache16_eq square125⟩
  · exact ⟨_,finite_of_packed 6 16 _ cache6_eq cache16_eq square126⟩
  · exact ⟨_,finite_of_packed 7 16 _ cache7_eq cache16_eq square127⟩
  · exact ⟨_,finite_of_packed 8 16 _ cache8_eq cache16_eq square128⟩
  · exact ⟨_,finite_of_packed 9 16 _ cache9_eq cache16_eq square129⟩
  · exact ⟨_,finite_of_packed 10 16 _ cache10_eq cache16_eq square130⟩
  · exact ⟨_,finite_of_packed 11 16 _ cache11_eq cache16_eq square131⟩
  · exact ⟨_,finite_of_packed 12 16 _ cache12_eq cache16_eq square132⟩
  · exact ⟨_,finite_of_packed 13 16 _ cache13_eq cache16_eq square133⟩
  · exact ⟨_,finite_of_packed 14 16 _ cache14_eq cache16_eq square134⟩
  · exact ⟨_,finite_of_packed 15 16 _ cache15_eq cache16_eq square135⟩

private theorem row17 (i : ℕ) (hi : i < 17) :
    ∃ u, finiteCheck i 17 (hints i) (hints 17) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 17 _ cache0_eq cache17_eq square136⟩
  · exact ⟨_,finite_of_packed 1 17 _ cache1_eq cache17_eq square137⟩
  · exact ⟨_,finite_of_packed 2 17 _ cache2_eq cache17_eq square138⟩
  · exact ⟨_,finite_of_packed 3 17 _ cache3_eq cache17_eq square139⟩
  · exact ⟨_,finite_of_packed 4 17 _ cache4_eq cache17_eq square140⟩
  · exact ⟨_,finite_of_packed 5 17 _ cache5_eq cache17_eq square141⟩
  · exact ⟨_,finite_of_packed 6 17 _ cache6_eq cache17_eq square142⟩
  · exact ⟨_,finite_of_packed 7 17 _ cache7_eq cache17_eq square143⟩
  · exact ⟨_,finite_of_packed 8 17 _ cache8_eq cache17_eq square144⟩
  · exact ⟨_,finite_of_packed 9 17 _ cache9_eq cache17_eq square145⟩
  · exact ⟨_,finite_of_packed 10 17 _ cache10_eq cache17_eq square146⟩
  · exact ⟨_,finite_of_packed 11 17 _ cache11_eq cache17_eq square147⟩
  · exact ⟨_,finite_of_packed 12 17 _ cache12_eq cache17_eq square148⟩
  · exact ⟨_,finite_of_packed 13 17 _ cache13_eq cache17_eq square149⟩
  · exact ⟨_,finite_of_packed 14 17 _ cache14_eq cache17_eq square150⟩
  · exact ⟨_,finite_of_packed 15 17 _ cache15_eq cache17_eq square151⟩
  · exact ⟨_,finite_of_packed 16 17 _ cache16_eq cache17_eq square152⟩

private theorem row18 (i : ℕ) (hi : i < 18) :
    ∃ u, finiteCheck i 18 (hints i) (hints 18) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 18 _ cache0_eq cache18_eq square153⟩
  · exact ⟨_,finite_of_packed 1 18 _ cache1_eq cache18_eq square154⟩
  · exact ⟨_,finite_of_packed 2 18 _ cache2_eq cache18_eq square155⟩
  · exact ⟨_,finite_of_packed 3 18 _ cache3_eq cache18_eq square156⟩
  · exact ⟨_,finite_of_packed 4 18 _ cache4_eq cache18_eq square157⟩
  · exact ⟨_,finite_of_packed 5 18 _ cache5_eq cache18_eq square158⟩
  · exact ⟨_,finite_of_packed 6 18 _ cache6_eq cache18_eq square159⟩
  · exact ⟨_,finite_of_packed 7 18 _ cache7_eq cache18_eq square160⟩
  · exact ⟨_,finite_of_packed 8 18 _ cache8_eq cache18_eq square161⟩
  · exact ⟨_,finite_of_packed 9 18 _ cache9_eq cache18_eq square162⟩
  · exact ⟨_,finite_of_packed 10 18 _ cache10_eq cache18_eq square163⟩
  · exact ⟨_,finite_of_packed 11 18 _ cache11_eq cache18_eq square164⟩
  · exact ⟨_,finite_of_packed 12 18 _ cache12_eq cache18_eq square165⟩
  · exact ⟨_,finite_of_packed 13 18 _ cache13_eq cache18_eq square166⟩
  · exact ⟨_,finite_of_packed 14 18 _ cache14_eq cache18_eq square167⟩
  · exact ⟨_,finite_of_packed 15 18 _ cache15_eq cache18_eq square168⟩
  · exact ⟨_,finite_of_packed 16 18 _ cache16_eq cache18_eq square169⟩
  · exact ⟨_,finite_of_packed 17 18 _ cache17_eq cache18_eq square170⟩

private theorem row19 (i : ℕ) (hi : i < 19) :
    ∃ u, finiteCheck i 19 (hints i) (hints 19) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 19 _ cache0_eq cache19_eq square171⟩
  · exact ⟨_,finite_of_packed 1 19 _ cache1_eq cache19_eq square172⟩
  · exact ⟨_,finite_of_packed 2 19 _ cache2_eq cache19_eq square173⟩
  · exact ⟨_,finite_of_packed 3 19 _ cache3_eq cache19_eq square174⟩
  · exact ⟨_,finite_of_packed 4 19 _ cache4_eq cache19_eq square175⟩
  · exact ⟨_,finite_of_packed 5 19 _ cache5_eq cache19_eq square176⟩
  · exact ⟨_,finite_of_packed 6 19 _ cache6_eq cache19_eq square177⟩
  · exact ⟨_,finite_of_packed 7 19 _ cache7_eq cache19_eq square178⟩
  · exact ⟨_,finite_of_packed 8 19 _ cache8_eq cache19_eq square179⟩
  · exact ⟨_,finite_of_packed 9 19 _ cache9_eq cache19_eq square180⟩
  · exact ⟨_,finite_of_packed 10 19 _ cache10_eq cache19_eq square181⟩
  · exact ⟨_,finite_of_packed 11 19 _ cache11_eq cache19_eq square182⟩
  · exact ⟨_,finite_of_packed 12 19 _ cache12_eq cache19_eq square183⟩
  · exact ⟨_,finite_of_packed 13 19 _ cache13_eq cache19_eq square184⟩
  · exact ⟨_,finite_of_packed 14 19 _ cache14_eq cache19_eq square185⟩
  · exact ⟨_,finite_of_packed 15 19 _ cache15_eq cache19_eq square186⟩
  · exact ⟨_,finite_of_packed 16 19 _ cache16_eq cache19_eq square187⟩
  · exact ⟨_,finite_of_packed 17 19 _ cache17_eq cache19_eq square188⟩
  · exact ⟨_,finite_of_packed 18 19 _ cache18_eq cache19_eq square189⟩

private theorem row20 (i : ℕ) (hi : i < 20) :
    ∃ u, finiteCheck i 20 (hints i) (hints 20) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 20 _ cache0_eq cache20_eq square190⟩
  · exact ⟨_,finite_of_packed 1 20 _ cache1_eq cache20_eq square191⟩
  · exact ⟨_,finite_of_packed 2 20 _ cache2_eq cache20_eq square192⟩
  · exact ⟨_,finite_of_packed 3 20 _ cache3_eq cache20_eq square193⟩
  · exact ⟨_,finite_of_packed 4 20 _ cache4_eq cache20_eq square194⟩
  · exact ⟨_,finite_of_packed 5 20 _ cache5_eq cache20_eq square195⟩
  · exact ⟨_,finite_of_packed 6 20 _ cache6_eq cache20_eq square196⟩
  · exact ⟨_,finite_of_packed 7 20 _ cache7_eq cache20_eq square197⟩
  · exact ⟨_,finite_of_packed 8 20 _ cache8_eq cache20_eq square198⟩
  · exact ⟨_,finite_of_packed 9 20 _ cache9_eq cache20_eq square199⟩
  · exact ⟨_,finite_of_packed 10 20 _ cache10_eq cache20_eq square200⟩
  · exact ⟨_,finite_of_packed 11 20 _ cache11_eq cache20_eq square201⟩
  · exact ⟨_,finite_of_packed 12 20 _ cache12_eq cache20_eq square202⟩
  · exact ⟨_,finite_of_packed 13 20 _ cache13_eq cache20_eq square203⟩
  · exact ⟨_,finite_of_packed 14 20 _ cache14_eq cache20_eq square204⟩
  · exact ⟨_,finite_of_packed 15 20 _ cache15_eq cache20_eq square205⟩
  · exact ⟨_,finite_of_packed 16 20 _ cache16_eq cache20_eq square206⟩
  · exact ⟨_,finite_of_packed 17 20 _ cache17_eq cache20_eq square207⟩
  · exact ⟨_,finite_of_packed 18 20 _ cache18_eq cache20_eq square208⟩
  · exact ⟨_,finite_of_packed 19 20 _ cache19_eq cache20_eq square209⟩

private theorem row21 (i : ℕ) (hi : i < 21) :
    ∃ u, finiteCheck i 21 (hints i) (hints 21) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 21 _ cache0_eq cache21_eq square210⟩
  · exact ⟨_,finite_of_packed 1 21 _ cache1_eq cache21_eq square211⟩
  · exact ⟨_,finite_of_packed 2 21 _ cache2_eq cache21_eq square212⟩
  · exact ⟨_,finite_of_packed 3 21 _ cache3_eq cache21_eq square213⟩
  · exact ⟨_,finite_of_packed 4 21 _ cache4_eq cache21_eq square214⟩
  · exact ⟨_,finite_of_packed 5 21 _ cache5_eq cache21_eq square215⟩
  · exact ⟨_,finite_of_packed 6 21 _ cache6_eq cache21_eq square216⟩
  · exact ⟨_,finite_of_packed 7 21 _ cache7_eq cache21_eq square217⟩
  · exact ⟨_,finite_of_packed 8 21 _ cache8_eq cache21_eq square218⟩
  · exact ⟨_,finite_of_packed 9 21 _ cache9_eq cache21_eq square219⟩
  · exact ⟨_,finite_of_packed 10 21 _ cache10_eq cache21_eq square220⟩
  · exact ⟨_,finite_of_packed 11 21 _ cache11_eq cache21_eq square221⟩
  · exact ⟨_,finite_of_packed 12 21 _ cache12_eq cache21_eq square222⟩
  · exact ⟨_,finite_of_packed 13 21 _ cache13_eq cache21_eq square223⟩
  · exact ⟨_,finite_of_packed 14 21 _ cache14_eq cache21_eq square224⟩
  · exact ⟨_,finite_of_packed 15 21 _ cache15_eq cache21_eq square225⟩
  · exact ⟨_,finite_of_packed 16 21 _ cache16_eq cache21_eq square226⟩
  · exact ⟨_,finite_of_packed 17 21 _ cache17_eq cache21_eq square227⟩
  · exact ⟨_,finite_of_packed 18 21 _ cache18_eq cache21_eq square228⟩
  · exact ⟨_,finite_of_packed 19 21 _ cache19_eq cache21_eq square229⟩
  · exact ⟨_,finite_of_packed 20 21 _ cache20_eq cache21_eq square230⟩

private theorem row22 (i : ℕ) (hi : i < 22) :
    ∃ u, finiteCheck i 22 (hints i) (hints 22) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 22 _ cache0_eq cache22_eq square231⟩
  · exact ⟨_,finite_of_packed 1 22 _ cache1_eq cache22_eq square232⟩
  · exact ⟨_,finite_of_packed 2 22 _ cache2_eq cache22_eq square233⟩
  · exact ⟨_,finite_of_packed 3 22 _ cache3_eq cache22_eq square234⟩
  · exact ⟨_,finite_of_packed 4 22 _ cache4_eq cache22_eq square235⟩
  · exact ⟨_,finite_of_packed 5 22 _ cache5_eq cache22_eq square236⟩
  · exact ⟨_,finite_of_packed 6 22 _ cache6_eq cache22_eq square237⟩
  · exact ⟨_,finite_of_packed 7 22 _ cache7_eq cache22_eq square238⟩
  · exact ⟨_,finite_of_packed 8 22 _ cache8_eq cache22_eq square239⟩
  · exact ⟨_,finite_of_packed 9 22 _ cache9_eq cache22_eq square240⟩
  · exact ⟨_,finite_of_packed 10 22 _ cache10_eq cache22_eq square241⟩
  · exact ⟨_,finite_of_packed 11 22 _ cache11_eq cache22_eq square242⟩
  · exact ⟨_,finite_of_packed 12 22 _ cache12_eq cache22_eq square243⟩
  · exact ⟨_,finite_of_packed 13 22 _ cache13_eq cache22_eq square244⟩
  · exact ⟨_,finite_of_packed 14 22 _ cache14_eq cache22_eq square245⟩
  · exact ⟨_,finite_of_packed 15 22 _ cache15_eq cache22_eq square246⟩
  · exact ⟨_,finite_of_packed 16 22 _ cache16_eq cache22_eq square247⟩
  · exact ⟨_,finite_of_packed 17 22 _ cache17_eq cache22_eq square248⟩
  · exact ⟨_,finite_of_packed 18 22 _ cache18_eq cache22_eq square249⟩
  · exact ⟨_,finite_of_packed 19 22 _ cache19_eq cache22_eq square250⟩
  · exact ⟨_,finite_of_packed 20 22 _ cache20_eq cache22_eq square251⟩
  · exact ⟨_,finite_of_packed 21 22 _ cache21_eq cache22_eq square252⟩

private theorem row23 (i : ℕ) (hi : i < 23) :
    ∃ u, finiteCheck i 23 (hints i) (hints 23) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 23 _ cache0_eq cache23_eq square253⟩
  · exact ⟨_,finite_of_packed 1 23 _ cache1_eq cache23_eq square254⟩
  · exact ⟨_,finite_of_packed 2 23 _ cache2_eq cache23_eq square255⟩
  · exact ⟨_,finite_of_packed 3 23 _ cache3_eq cache23_eq square256⟩
  · exact ⟨_,finite_of_packed 4 23 _ cache4_eq cache23_eq square257⟩
  · exact ⟨_,finite_of_packed 5 23 _ cache5_eq cache23_eq square258⟩
  · exact ⟨_,finite_of_packed 6 23 _ cache6_eq cache23_eq square259⟩
  · exact ⟨_,finite_of_packed 7 23 _ cache7_eq cache23_eq square260⟩
  · exact ⟨_,finite_of_packed 8 23 _ cache8_eq cache23_eq square261⟩
  · exact ⟨_,finite_of_packed 9 23 _ cache9_eq cache23_eq square262⟩
  · exact ⟨_,finite_of_packed 10 23 _ cache10_eq cache23_eq square263⟩
  · exact ⟨_,finite_of_packed 11 23 _ cache11_eq cache23_eq square264⟩
  · exact ⟨_,finite_of_packed 12 23 _ cache12_eq cache23_eq square265⟩
  · exact ⟨_,finite_of_packed 13 23 _ cache13_eq cache23_eq square266⟩
  · exact ⟨_,finite_of_packed 14 23 _ cache14_eq cache23_eq square267⟩
  · exact ⟨_,finite_of_packed 15 23 _ cache15_eq cache23_eq square268⟩
  · exact ⟨_,finite_of_packed 16 23 _ cache16_eq cache23_eq square269⟩
  · exact ⟨_,finite_of_packed 17 23 _ cache17_eq cache23_eq square270⟩
  · exact ⟨_,finite_of_packed 18 23 _ cache18_eq cache23_eq square271⟩
  · exact ⟨_,finite_of_packed 19 23 _ cache19_eq cache23_eq square272⟩
  · exact ⟨_,finite_of_packed 20 23 _ cache20_eq cache23_eq square273⟩
  · exact ⟨_,finite_of_packed 21 23 _ cache21_eq cache23_eq square274⟩
  · exact ⟨_,finite_of_packed 22 23 _ cache22_eq cache23_eq square275⟩

private theorem row24 (i : ℕ) (hi : i < 24) :
    ∃ u, finiteCheck i 24 (hints i) (hints 24) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 24 _ cache0_eq cache24_eq square276⟩
  · exact ⟨_,finite_of_packed 1 24 _ cache1_eq cache24_eq square277⟩
  · exact ⟨_,finite_of_packed 2 24 _ cache2_eq cache24_eq square278⟩
  · exact ⟨_,finite_of_packed 3 24 _ cache3_eq cache24_eq square279⟩
  · exact ⟨_,finite_of_packed 4 24 _ cache4_eq cache24_eq square280⟩
  · exact ⟨_,finite_of_packed 5 24 _ cache5_eq cache24_eq square281⟩
  · exact ⟨_,finite_of_packed 6 24 _ cache6_eq cache24_eq square282⟩
  · exact ⟨_,finite_of_packed 7 24 _ cache7_eq cache24_eq square283⟩
  · exact ⟨_,finite_of_packed 8 24 _ cache8_eq cache24_eq square284⟩
  · exact ⟨_,finite_of_packed 9 24 _ cache9_eq cache24_eq square285⟩
  · exact ⟨_,finite_of_packed 10 24 _ cache10_eq cache24_eq square286⟩
  · exact ⟨_,finite_of_packed 11 24 _ cache11_eq cache24_eq square287⟩
  · exact ⟨_,finite_of_packed 12 24 _ cache12_eq cache24_eq square288⟩
  · exact ⟨_,finite_of_packed 13 24 _ cache13_eq cache24_eq square289⟩
  · exact ⟨_,finite_of_packed 14 24 _ cache14_eq cache24_eq square290⟩
  · exact ⟨_,finite_of_packed 15 24 _ cache15_eq cache24_eq square291⟩
  · exact ⟨_,finite_of_packed 16 24 _ cache16_eq cache24_eq square292⟩
  · exact ⟨_,finite_of_packed 17 24 _ cache17_eq cache24_eq square293⟩
  · exact ⟨_,finite_of_packed 18 24 _ cache18_eq cache24_eq square294⟩
  · exact ⟨_,finite_of_packed 19 24 _ cache19_eq cache24_eq square295⟩
  · exact ⟨_,finite_of_packed 20 24 _ cache20_eq cache24_eq square296⟩
  · exact ⟨_,finite_of_packed 21 24 _ cache21_eq cache24_eq square297⟩
  · exact ⟨_,finite_of_packed 22 24 _ cache22_eq cache24_eq square298⟩
  · exact ⟨_,finite_of_packed 23 24 _ cache23_eq cache24_eq square299⟩

private theorem row25 (i : ℕ) (hi : i < 25) :
    ∃ u, finiteCheck i 25 (hints i) (hints 25) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 25 _ cache0_eq cache25_eq square300⟩
  · exact ⟨_,finite_of_packed 1 25 _ cache1_eq cache25_eq square301⟩
  · exact ⟨_,finite_of_packed 2 25 _ cache2_eq cache25_eq square302⟩
  · exact ⟨_,finite_of_packed 3 25 _ cache3_eq cache25_eq square303⟩
  · exact ⟨_,finite_of_packed 4 25 _ cache4_eq cache25_eq square304⟩
  · exact ⟨_,finite_of_packed 5 25 _ cache5_eq cache25_eq square305⟩
  · exact ⟨_,finite_of_packed 6 25 _ cache6_eq cache25_eq square306⟩
  · exact ⟨_,finite_of_packed 7 25 _ cache7_eq cache25_eq square307⟩
  · exact ⟨_,finite_of_packed 8 25 _ cache8_eq cache25_eq square308⟩
  · exact ⟨_,finite_of_packed 9 25 _ cache9_eq cache25_eq square309⟩
  · exact ⟨_,finite_of_packed 10 25 _ cache10_eq cache25_eq square310⟩
  · exact ⟨_,finite_of_packed 11 25 _ cache11_eq cache25_eq square311⟩
  · exact ⟨_,finite_of_packed 12 25 _ cache12_eq cache25_eq square312⟩
  · exact ⟨_,finite_of_packed 13 25 _ cache13_eq cache25_eq square313⟩
  · exact ⟨_,finite_of_packed 14 25 _ cache14_eq cache25_eq square314⟩
  · exact ⟨_,finite_of_packed 15 25 _ cache15_eq cache25_eq square315⟩
  · exact ⟨_,finite_of_packed 16 25 _ cache16_eq cache25_eq square316⟩
  · exact ⟨_,finite_of_packed 17 25 _ cache17_eq cache25_eq square317⟩
  · exact ⟨_,finite_of_packed 18 25 _ cache18_eq cache25_eq square318⟩
  · exact ⟨_,finite_of_packed 19 25 _ cache19_eq cache25_eq square319⟩
  · exact ⟨_,finite_of_packed 20 25 _ cache20_eq cache25_eq square320⟩
  · exact ⟨_,finite_of_packed 21 25 _ cache21_eq cache25_eq square321⟩
  · exact ⟨_,finite_of_packed 22 25 _ cache22_eq cache25_eq square322⟩
  · exact ⟨_,finite_of_packed 23 25 _ cache23_eq cache25_eq square323⟩
  · exact ⟨_,finite_of_packed 24 25 _ cache24_eq cache25_eq square324⟩

private theorem row26 (i : ℕ) (hi : i < 26) :
    ∃ u, finiteCheck i 26 (hints i) (hints 26) u := by
  interval_cases i
  · exact ⟨_,finite_of_packed 0 26 _ cache0_eq cache26_eq square325⟩
  · exact ⟨_,finite_of_packed 1 26 _ cache1_eq cache26_eq square326⟩
  · exact ⟨_,finite_of_packed 2 26 _ cache2_eq cache26_eq square327⟩
  · exact ⟨_,finite_of_packed 3 26 _ cache3_eq cache26_eq square328⟩
  · exact ⟨_,finite_of_packed 4 26 _ cache4_eq cache26_eq square329⟩
  · exact ⟨_,finite_of_packed 5 26 _ cache5_eq cache26_eq square330⟩
  · exact ⟨_,finite_of_packed 6 26 _ cache6_eq cache26_eq square331⟩
  · exact ⟨_,finite_of_packed 7 26 _ cache7_eq cache26_eq square332⟩
  · exact ⟨_,finite_of_packed 8 26 _ cache8_eq cache26_eq square333⟩
  · exact ⟨_,finite_of_packed 9 26 _ cache9_eq cache26_eq square334⟩
  · exact ⟨_,finite_of_packed 10 26 _ cache10_eq cache26_eq square335⟩
  · exact ⟨_,finite_of_packed 11 26 _ cache11_eq cache26_eq square336⟩
  · exact ⟨_,finite_of_packed 12 26 _ cache12_eq cache26_eq square337⟩
  · exact ⟨_,finite_of_packed 13 26 _ cache13_eq cache26_eq square338⟩
  · exact ⟨_,finite_of_packed 14 26 _ cache14_eq cache26_eq square339⟩
  · exact ⟨_,finite_of_packed 15 26 _ cache15_eq cache26_eq square340⟩
  · exact ⟨_,finite_of_packed 16 26 _ cache16_eq cache26_eq square341⟩
  · exact ⟨_,finite_of_packed 17 26 _ cache17_eq cache26_eq square342⟩
  · exact ⟨_,finite_of_packed 18 26 _ cache18_eq cache26_eq square343⟩
  · exact ⟨_,finite_of_packed 19 26 _ cache19_eq cache26_eq square344⟩
  · exact ⟨_,finite_of_packed 20 26 _ cache20_eq cache26_eq square345⟩
  · exact ⟨_,finite_of_packed 21 26 _ cache21_eq cache26_eq square346⟩
  · exact ⟨_,finite_of_packed 22 26 _ cache22_eq cache26_eq square347⟩
  · exact ⟨_,finite_of_packed 23 26 _ cache23_eq cache26_eq square348⟩
  · exact ⟨_,finite_of_packed 24 26 _ cache24_eq cache26_eq square349⟩
  · exact ⟨_,finite_of_packed 25 26 _ cache25_eq cache26_eq square350⟩

theorem doubleChecked (i j : ℕ) (h : i < j) (hj : j < 27) :
    ∃ u, finiteCheck i j (hints i) (hints j) u := by
  have lo : 0 < j := by omega
  interval_cases j
  · exact row1 i h
  · exact row2 i h
  · exact row3 i h
  · exact row4 i h
  · exact row5 i h
  · exact row6 i h
  · exact row7 i h
  · exact row8 i h
  · exact row9 i h
  · exact row10 i h
  · exact row11 i h
  · exact row12 i h
  · exact row13 i h
  · exact row14 i h
  · exact row15 i h
  · exact row16 i h
  · exact row17 i h
  · exact row18 i h
  · exact row19 i h
  · exact row20 i h
  · exact row21 i h
  · exact row22 i h
  · exact row23 i h
  · exact row24 i h
  · exact row25 i h
  · exact row26 i h

end FP.Three.Net

namespace FP.Three
open Descent

theorem finite_verified (r : I) (i j : V) (hi : i ∈ rep r) (hj : j ∈ rep r)
    (lt : i < j) :
    face table.h (rep r) i j ≤ sigma ((rep r).card-2) := by
  have a := Net.oneChecked i.val (Finset.mem_filter.mp hi).2.1
  have b := Net.oneChecked j.val (Finset.mem_filter.mp hj).2.1
  obtain ⟨u,e⟩ := Net.doubleChecked i.val j.val lt (Finset.mem_filter.mp hj).2.1
  exact Net.finite_of_check r hi hj a b e

theorem squares_verified : SquareTests table := square_tests_of_finite finite_verified

end FP.Three
