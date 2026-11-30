import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SixSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13EightSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13PureCuts
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1900000
def SquarePairs (K:Candidate) (f:V→OperandId 20) (c:Bool):Prop:=
  (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2
theorem squarePairs (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool)
    (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    ((paired f).card=6 ∨ (paired f).card=7) ∧ SquarePairs K f c:=by
  have lo:=allAtLeastSix K ho pref
  have hi:(paired f).card≤8:=by by_contra! many;have h:=manyShared K ho pref tight c many;omega
  have ne:=eightSquareClosed K ho pref tight c
  have k:(paired f).card=6 ∨ (paired f).card=7:=by by_contra! no;exact ne (by omega) a b e
  refine ⟨k,?_⟩
  have both {d} (aa:(core K.A K.B d).card=10) (bb:(core K.A K.B (!d)).card=10) (ed:edges (core K.A K.B d) (core K.A K.B (!d))=15)
      (ord:(pureSigns K f d).card≤(pureSigns K f (!d)).card) :SquarePairs K f d:=by
    have table:=square15Coarse K ho pref tight d aa bb ed ord
    by_cases two:SquarePairs K f d
    · exact two
    change ¬(_=2 ∧ _=2) at two
    rcases k with six|sev
    · by_cases one:(pureSigns K f d).card=1
      · obtain ⟨col,row⟩:=square15Degrees K d aa bb ed
        exact (noOneSix (D:=actual K f d) ⟨ho,pref,tight,six,aa,bb,one,rfl,rfl,rfl,fun v vm=>(col v vm).trans (by decide),fun v vm=>(row v vm).trans (by decide)⟩ ed (by omega)).elim
      · simp [twelveRest,six,one,two] at table
    · simp [twelveRest,sev,two] at table
  rcases le_total (pureSigns K f c).card (pureSigns K f (!c)).card with x|x
  · exact both a b e x
  · obtain ⟨b',a'⟩:=both b (by simpa only [Bool.not_not] using a) (by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e) (by simpa only [Bool.not_not] using x)
    exact ⟨by simpa only [Bool.not_not] using a',b'⟩
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.squarePairs

