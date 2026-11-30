import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ETheory
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EReal
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ELayer00
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8SevenSparse
namespace Cached8101.Cross
open SixCore (core)
attribute [local irreducible] core near vertices
theorem nineTwiceAtLeastTwelve (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9) :
    12≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  have prev:=nineAtLeastEleven K ho pref a b
  by_contra! short
  have e : edges (core K.A K.B c) (core K.A K.B (!c))=11:=by omega
  obtain ⟨kr,col,right,_⟩:=residualEleven K ho pref a b e
  have k:=kr.resolve_left (sevenSparseImpossible K ho pref a b e)
  have er : edges (core K.A K.B (!c)) (core K.A K.B c)=11:=(symmetric _ _).trans e
  have flip:=residualEleven K ho pref (c:=!c) b (by simpa only [Bool.not_not] using a) (by simpa only [Bool.not_not] using er)
  simp only [Bool.not_not] at flip
  obtain ⟨_,row,left,_⟩:=flip
  have D:=Eight.Frame.theory K ho pref k (by omega : (liveLabels K f c).card≤4)
    (by omega : (liveLabels K f (!c)).card≤4) e.le row col
  obtain ⟨J⟩:=Eight.realFrame K ho pref a b k
  exact CutEight.Certificate.n1256 D ⟨J,fun z h => (Finset.notMem_empty _ h).elim⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.nineTwiceAtLeastTwelve

