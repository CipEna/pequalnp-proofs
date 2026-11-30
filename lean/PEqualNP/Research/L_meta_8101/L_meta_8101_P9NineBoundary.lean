import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ClearLabels
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9SharpWindows
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] near core pureSigns unusedSigns
set_option maxHeartbeats 1000000
theorem nineAtThirteen (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) (k : (paired f).card=9) :
    (pureSigns K f (!c)).card=2 ∧ (mixed K f c).card=3 ∧
    (clearLabels K f c).card=5 ∧ clearLabels K f c=freeFor K f c ∧
    (∀s∈mixed K f c,Disjoint (vertices K.A K.B s) (unpairedVertices K f c)) := by
  let Z:=unpairedVertices K f c
  let G:=guarded f c Z
  let T:=tagged f c
  let M:=tagged f (!c)
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  have gt : G⊆T:=Finset.sdiff_subset
  have same : T=A:=Finset.eq_of_subset_of_card_le (taggedInCore ho pref c) (by rw [a,taggedCount ho,k])
  have strict:=clearLabelVisitors K ho pref c G gt (fun _ gm => guardMiss gm)
  have loss:=guardLoss (f:=f) (c:=c) Z
  have sp : edges T Z+edges T M=13:=by
    change edges T (B \ M)+edges T M=13
    exact (Finset.sum_sdiff (taggedInCore ho pref (!c))).trans ((congrArg (fun X => edges X B) same).trans e)
  have tc : T.card=9:=(taggedCount ho _).trans k
  have floor:=(thirteenTagFloor K ho pref a b e).2.2 k
  have live1:=thirteenLabels K ho pref a b e
  have uniq:=thirteenOtherUnique K ho pref a b e
  obtain ⟨live2,pure,mix⟩:=nineThirteenLive K ho pref a b e k
  have parts:=partsCount K ho c
  have free:=freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card:=by unfold unusedSigns; exact sharedUnusedCount ho
  have fr : clearLabels K f c⊆freeFor K f c:=(Finset.filter_subset _ _ : clearLabels K f c⊆liveLabels K f c).trans (Finset.filter_subset _ _)
  have fl : (clearLabels K f c).card≤(liveLabels K f c).card:=Finset.card_le_card (Finset.filter_subset _ _)
  have fc:=Finset.card_le_card fr
  have zz : edges G M≤edges T M:=edgesMono gt (Finset.Subset.refl M)
  change T.card≤G.card+edges T Z at loss
  change (4*G.card≤edges G M+6*_ ∨ 4*G.card<edges G M+4*_+2*_) ∨ (_≤edges G M+2*_ ∧ _≤edges G M+6*_) at strict
  have lo : 12≤edges T M:=by have g:=floor.1; change 12+_≤edges T M at g; omega
  have five : (clearLabels K f c).card=5:=by omega
  have qp : 0<(pureSigns K f (!c)).card:=by
    obtain ⟨x,xm⟩:=Finset.card_pos.mp (show 0<(tagged f (!c)).card by rw [taggedCount ho,k]; decide)
    obtain ⟨s,sm,_⟩:=corePureSign K ho (taggedInCore ho pref _ xm)
    exact Finset.card_pos.mpr ⟨s,sm⟩
  have q : (pureSigns K f (!c)).card=2:=by omega
  have eq:=Finset.eq_of_subset_of_card_le fr (by omega)
  refine ⟨q,by omega,five,eq,?_⟩
  intro s sm
  have ss : s∈clearLabels K f c:=eq ▸ (Finset.mem_sdiff.mp sm).1
  exact (Finset.mem_filter.mp ss).2
end Cached8101.Cross
#print axioms Cached8101.Cross.nineAtThirteen

