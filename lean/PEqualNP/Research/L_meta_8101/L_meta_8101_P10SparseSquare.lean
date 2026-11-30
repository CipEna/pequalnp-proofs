import PEqualNP.Research.L_meta_8101.L_meta_8101_P10PartialTickets
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SixSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SquareSevenASMALL
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SquareSevenBSMALL
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SquareSevenBOTHSMALL
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10NewFloors
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EightClosure
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open LinearBudget
open ProfileRoute (h)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 950000
theorem sparseSquareSorted (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=12)
    (sorted : (pureSigns K f c).card≤(pureSigns K f (!c)).card) : False := by
  classical
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have tab : ∀d : Fin 6,admissibleDegree 9 9 12 d.val=true → d.val≤4:=by decide
  have col (v) (vb : v∈B) : degree A v≤4:=by
    have d:=selectedDegree ap bp vb
    rw [a,b,e] at d
    exact tab ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ d
  have row (v) (va : v∈A) : degree B v≤4:=by
    have d:=selectedDegree bp (by simpa only [Bool.not_not] using ap) va
    rw [b,a,symmetric B A,e] at d
    exact tab ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ d
  have upper : edges (tagged f c) (tagged f (!c))≤12:=(edgesMono (taggedInCore ho pref c) (taggedInCore ho pref (!c))).trans e.le
  have parts:=partsCount K ho c; have lb:=allAtLeastSix K ho pref
  have ub:=(taggedCount ho c).symm.le.trans (Finset.card_le_card (taggedInCore ho pref c))
  rw [a] at ub
  obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f c).card by rw [taggedCount ho]; omega)
  obtain ⟨j,jp,_⟩:=corePureSign K ho (taggedInCore ho pref c xt)
  have pos : 1≤(pureSigns K f c).card:=Finset.card_pos.mpr ⟨j,jp⟩
  have opts : (paired f).card=6 ∨ (paired f).card=7 ∨ (paired f).card=8 ∨ (paired f).card=9:=by omega
  rcases opts with six|seven|eight|nine
  · by_cases both : (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2
    · exact sixSquareImpossible K ho pref tight c six a b both.1 both.2 (by omega) col row e
    · exact reject K ho pref tight c (sparseTickets6 pos sorted (parts.trans six) both) six a b rfl rfl rfl col row (Nat.zero_le _) upper e.le
  · by_cases both : (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2
    · have m : (mixed K f c).card=1:=by omega
      obtain ⟨sign,unique⟩:=Finset.card_eq_one.mp m
      let temp : Kind:=if h K f (!c) sign=0 then .left else if h K f c sign=0 then .right else .both
      have mode : ∀s∈mixed K f c,present temp (h K f c s) (h K f (!c) s):=by
        intro s sm; obtain rfl:=Finset.mem_singleton.mp (unique ▸ sm)
        unfold temp; split_ifs <;> simp only [present] <;> omega
      have ticket : SevenSquareTicket temp 0 12:=by
        cases temp
        · exact SquareSevenASMALL.checked
        · exact SquareSevenBSMALL.checked
        · exact SquareSevenBOTHSMALL.checked
      exact sevenSquareReject K ho pref tight c ticket seven a b both.1 both.2 m col row (Nat.zero_le _) upper e mode
    · exact reject K ho pref tight c (sparseTickets7 pos sorted (parts.trans seven) both) seven a b rfl rfl rfl col row (Nat.zero_le _) upper e.le
  · exact reject K ho pref tight c (sparseTickets8 pos sorted (parts.trans eight)) eight a b rfl rfl rfl col row (Nat.zero_le _) upper e.le
  · exact squareNineTwelveClosed K ho pref c nine a b e

theorem squareAtLeastThirteen (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9) :
    13≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  have prev:=nineTwiceAtLeastTwelve K ho pref a b
  by_contra! low
  have e : edges (core K.A K.B c) (core K.A K.B (!c))=12:=by omega
  by_cases sort : (pureSigns K f c).card≤(pureSigns K f (!c)).card
  · exact sparseSquareSorted K ho pref tight c a b e sort
  · apply sparseSquareSorted K ho pref tight (!c) b
    · simpa only [Bool.not_not] using a
    · rw [Bool.not_not,symmetric]; exact e
    · rw [Bool.not_not]; omega
end Cached8101.Cross
#print axioms Cached8101.Cross.squareAtLeastThirteen

