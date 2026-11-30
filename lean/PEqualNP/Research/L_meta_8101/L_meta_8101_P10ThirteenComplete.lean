import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertE82
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertE83
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SevenASMALL
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SevenATEN
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SevenBSMALL
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SevenBTEN
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SevenBOTHSMALL
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SevenBOTHTEN
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10NineClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9SixClosure
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open LinearBudget
open ProfileRoute (h)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 850000
theorem noThirteen (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (twoOnTen : 7≤(paired f).card → 2≤(pureSigns K f (!c)).card)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) : False := by
  classical
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have cap : ∀y∈B,degree A y≤2:=(thirteenProfile ap bp a b e).inside
  have other (y) (ya : y∈A) : degree B y≤3:=by
    have d:=selectedDegree bp (by simpa only [Bool.not_not] using ap) ya
    rw [symmetric B A,e,b,a] at d
    exact (by decide : ∀u : Fin 6,admissibleDegree 10 9 13 u.val=true → u.val≤3)
      ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ d
  have lb:=allAtLeastSix K ho pref
  have notSix:=sixAtThirteenImpossible K ho pref a b e
  have ub:=(taggedCount ho c).symm.le.trans (Finset.card_le_card (taggedInCore ho pref c))
  rw [a] at ub
  have notNine (k : (paired f).card=9) := nineThirteenClosed K ho pref (!c) (by simpa only [Bool.not_not] using a)
    b (by simpa only [Bool.not_not] using e) k
  have counts:=thirteenShape K ho pref a b e; have low:=thirteenTagFloor K ho pref a b e
  let z:=edges (tagged f c) (tagged f (!c))
  by_cases seven : (paired f).card=7
  · obtain ⟨p,q,m,windows⟩:=counts.1 seven
    obtain ⟨sign,unique⟩:=Finset.card_eq_one.mp m
    let temp : Kind:=if h K f (!c) sign=0 then .left else if h K f c sign=0 then .right else .both
    have mode : ∀s∈mixed K f c,present temp (h K f c s) (h K f (!c) s):=by
      intro s sm; obtain rfl:=Finset.mem_singleton.mp (unique ▸ sm)
      unfold temp; split_ifs <;> simp only [present] <;> omega
    have l := low.1 seven
    have run {lo hi} (ticket : SevenTicket temp lo hi) (zl : lo≤z) (zh : z≤hi) : False:=
      sevenReject K ho pref tight c ticket seven a b p q m cap other zl zh e mode
    by_cases last : z=10
    · apply run (lo:=10) (hi:=10) _ last.ge last.le
      cases temp
      · exact SevenATEN.checked
      · exact SevenBTEN.checked
      · exact SevenBOTHTEN.checked
    · have lo : 6≤z:=by change 6+_≤z at l; omega
      have hi : z≤8:=by change z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=10 at windows; omega
      apply run (lo:=6) (hi:=8) _ lo hi
      cases temp
      · exact SevenASMALL.checked
      · exact SevenBSMALL.checked
      · exact SevenBOTHSMALL.checked
  · have optsK : (paired f).card=6 ∨ (paired f).card=8 ∨ (paired f).card=9 := by omega
    have eight : (paired f).card=8 := optsK.resolve_left notSix |>.resolve_right notNine
    obtain ⟨p,opts⟩:=counts.2 eight
    have left:=low.2.1 eight
    have zlo : 8≤z:=by change 8+_≤z at left; omega
    have qtwo:=twoOnTen (by omega)
    rcases opts with bad | ⟨q,m,_,upper⟩ | ⟨q,m,_,upper⟩
    · omega
    · exact reject K ho pref tight c E82.checked eight a b p q m cap other zlo upper e.le
    · exact reject K ho pref tight c E83.checked eight a b p q m cap other zlo upper e.le
end Cached8101.Cross
#print axioms Cached8101.Cross.noThirteen
