import PEqualNP.Research.L_meta_8101.L_meta_8101_P15EightAll
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Final6X9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Final6X10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Final7X9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Final7X10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11NineGlobal
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101SixOrMore
namespace Cached8101.Cross.BlockBudget.P15Front
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1200000
def rows (b k p q:Nat):List (TypeCount×Caps):=
  match b,k with
  | 9,6 => P15Final6X9.rows p q
  | 9,7 => P15Final7X9.rows p q
  | 10,6 => P15Final6X10.rows p q
  | 10,7 => P15Final7X10.rows p q
  | _,_ => []
abbrev Entry:=Nat×Nat×Nat×TypeCount×Caps
def entries (b:Nat):List Entry:=[6,7].flatMap fun k=>
  (List.range 6).flatMap fun p=>(List.range 6).flatMap fun q=>
    (rows b k p q).map fun v=>(k,p,q,v.1,v.2)
theorem counts:(entries 9).length=3 ∧ (entries 10).length=20 ∧
    (entries 9).Nodup ∧ (entries 10).Nodup:=by decide +kernel
theorem sharpFront (K:Candidate) {f S c b} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (bs:(core K.A K.B (!c)).card=b)
    (pick:b=9 ∨ b=10) (e:edges (core K.A K.B c) (core K.A K.B (!c))=b+5)
    (sort:b=9→(pureSigns K f c).card≤(pureSigns K f (!c)).card):
    ((paired f).card,(pureSigns K f c).card,(pureSigns K f (!c)).card,countTypes K f c,actual K f c)∈entries b:=by
  have lo:=allAtLeastSix K ho pref
  have hi:(paired f).card<9:=by
    by_contra! big
    have bound:=manyShared K ho pref tight c big;rcases pick with rfl|rfl <;> omega
  have ne:(paired f).card≠8:=by
    intro eight;have floor:=eightAllFloor K ho pref tight eight a bs pick;omega
  have kk:(paired f).card=6 ∨ (paired f).card=7:=by omega
  have C:=stateAtFront K ho pref tight a bs pick e
  have parts:=partsCount K ho c
  have pp:=positivePure K ho pref c (by omega)
  have qq:=positivePure K ho pref (!c) (by omega)
  have inside:(countTypes K f c,actual K f c)∈rows b (paired f).card (pureSigns K f c).card (pureSigns K f (!c)).card:=by
    rcases pick with rfl|rfl <;> rcases kk with h|h <;> rw [h] at C ⊢
    · exact P15Final6X9.checked C (P15Family6X9.checked C (sort rfl) e)
    · exact P15Final7X9.checked C (P15Family7X9.checked C (sort rfl) e)
    · exact P15Final6X10.checked C (P15Family6X10.checked C e)
    · exact P15Final7X10.checked C (P15Family7X10.checked C e)
  apply List.mem_flatMap.mpr
  exact ⟨_,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using kk,
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨_,inside,rfl⟩⟩⟩⟩
end Cached8101.Cross.BlockBudget.P15Front
#print axioms Cached8101.Cross.BlockBudget.P15Front.counts
#print axioms Cached8101.Cross.BlockBudget.P15Front.sharpFront
