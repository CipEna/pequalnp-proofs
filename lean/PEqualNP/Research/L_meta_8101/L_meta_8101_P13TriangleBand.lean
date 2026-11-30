import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Remainder
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ActualScores
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core pureSigns vertices
set_option maxHeartbeats 1200000

theorem TriangleFrame.fringeBand {c P L A B} (F:TriangleFrame c P L)
    (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (pa:P⊆A) (lb:L⊆B)
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) {Y:Finset V} (ys:Y⊆B\L) :
    Y.card≤edges A Y ∧ edges A Y≤Y.card+1:=by
  have all:=F.squareMatching ap bp pa lb aa bb e
  have six:edges P L=6:=by unfold edges;rw [Finset.sum_congr rfl F.twoL,Finset.sum_const,smul_eq_mul,F.sizeL]
  have seven:edges P B=7:=(F.squareSlice ap bp pa lb aa bb e).1
  have pay:=Finset.sum_sdiff (f:=degree P) lb
  change edges P (B\L)+edges P L=edges P B at pay
  have one:=edgesMono (Finset.Subset.refl P) ys
  have rem:edges (A\P) Y=Y.card:=by
    unfold edges;rw [Finset.sum_congr rfl (fun v vm=>all.2 v (ys vm)),Finset.sum_const,smul_eq_mul,Nat.mul_one]
  have split:=splitShore pa Y
  omega

namespace BlockBudget
def TripleBand (j:Nat) (D:Caps):Prop:=j≤D.y+D.w ∧ D.y+D.w≤j+1 ∧ j≤D.x+D.w ∧ D.x+D.w≤j+1
instance (j D):Decidable (TripleBand j D):=by unfold TripleBand;infer_instance

theorem taggedTriangleBand {K:Candidate} {f c P L} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (F:TriangleFrame c P L) (pt:P⊆tagged f c) (lm:L⊆tagged f (!c))
    (aa:(core K.A K.B c).card=10) (bb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) : TripleBand (10-(paired f).card) (actual K f c):=by
  let A:=core K.A K.B c;let B:=core K.A K.B (!c)
  have ap:A⊆sameColor c:=fun _ h=>mem_sameColor.mpr (coreMem.mp h).1
  have bp:B⊆sameColor (!c):=fun _ h=>mem_sameColor.mpr (coreMem.mp h).1
  have ta:=taggedInCore ho pref c
  have mb:=taggedInCore ho pref (!c)
  have right:=F.fringeBand ap bp (pt.trans ta) (lm.trans mb) aa bb e (Y:=fringe K f (!c))
    (fun _ h=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,fun ne=>(Finset.mem_sdiff.mp h).2 (lm ne)⟩)
  have left:=F.flip.fringeBand bp (by simpa only [Bool.not_not] using ap) (lm.trans mb) (pt.trans ta) bb aa ((symmetric B A).trans e) (Y:=fringe K f c)
    (fun _ h=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,fun ne=>(Finset.mem_sdiff.mp h).2 (pt ne)⟩)
  have card (d) (ad:(core K.A K.B d).card=10):(fringe K f d).card=10-(paired f).card:=by
    unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref d),ad,taggedCount ho]
  rw [card c aa] at left
  rw [card (!c) bb] at right
  have r:=splitShore ta (fringe K f (!c))
  have l:=splitShore mb (fringe K f c)
  change (actual K f c).w+(actual K f c).y=edges A (fringe K f (!c)) at r
  rw [symmetric (core K.A K.B (!c)\tagged f (!c)) (fringe K f c),symmetric (tagged f (!c)) (fringe K f c)] at l
  change (actual K f c).w+(actual K f c).x=edges B (fringe K f c) at l
  unfold TripleBand
  omega

theorem noOutsideTriple {K:Candidate} {f c T M J} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (D:Packing T M J) (ts:T⊆tagged f c) (ms:M⊆tagged f (!c))
    (aa:(core K.A K.B c).card=10) (bb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15)
    (outside:¬TripleBand (10-(paired f).card) (actual K f c)) (s): (D.group s).card≤2:=by
  by_contra! h
  have upper:=D.groupCapThree s
  have F:=D.tripleFrame (ts.trans (Finset.filter_subset _ _)) (ms.trans (Finset.filter_subset _ _)) (s:=s) (by omega)
  exact outside (taggedTriangleBand ho pref F ((Finset.filter_subset _ _).trans ts)
    (Finset.image_subset_iff.mpr fun p pm=>ms (D.mates p (Finset.mem_filter.mp pm).1)) aa bb e)
end BlockBudget
end Cached8101.Cross
#print axioms Cached8101.Cross.BlockBudget.noOutsideTriple

