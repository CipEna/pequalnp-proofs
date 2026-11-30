import PEqualNP.Research.L_meta_8101.L_meta_8101_P12SquareTables
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Anchor
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14ClearBound
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] vertices near core pureSigns
set_option maxHeartbeats 1100000
theorem labelCutParts {V' J:Type} [DecidableEq V'] [DecidableEq J] (lab:V'→J)
    (U:Finset V') (l h:J) (ne:l≠h) (two:∀p∈U,lab p=l ∨ lab p=h):
    (U.filter (fun p=>lab p=l)).card+(U.filter (fun p=>lab p=h)).card=U.card:=by
  have apart:Disjoint (U.filter (fun p=>lab p=l)) (U.filter (fun p=>lab p=h)):=
    Finset.disjoint_left.mpr (fun _ a b=>ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2))
  rw [←Finset.card_union_of_disjoint apart]
  apply congrArg Finset.card
  apply Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  intro p pm;rcases two p pm with eq|eq
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pm,eq⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,eq⟩)
theorem anchorCount {K:Candidate} {f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} {H:Finset V} (G:Anchored K f c R (fun _=>H))
    (two:(pureSigns K f c).card=2) (k:(paired f).card=7)
    (aa:(core K.A K.B c).card=10) (bb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15)
    (fr:((clearOf (core K.A K.B c) (H ∪ fringe K f (!c))) \ tagged f c).card≤2):
    (clearOf (core K.A K.B c) (H ∪ fringe K f (!c))).card≤3:=by
  classical
  obtain ⟨lab,pure,holds,route⟩:=G
  let A:=core K.A K.B c;let B:=core K.A K.B (!c);let T:=tagged f c
  let C:=clearOf A (H ∪ fringe K f (!c))
  have ca:C⊆A:=Finset.sdiff_subset
  have ta:T⊆A:=taggedInCore ho pref c
  have mb:=taggedInCore ho pref (!c)
  let cut (U:Finset V) (s:OperandId 20):=U.filter fun p=>lab p=s
  have act (s):AnchorCell (cut T s) (cut C s) B:=by
    refine ⟨R.toPacking.mate,fun p pm=>mb (R.toPacking.mates p (Finset.mem_filter.mp pm).1),
      fun _ pm _ qm=>R.toPacking.unique (Finset.mem_filter.mp pm).1 (Finset.mem_filter.mp qm).1,?_⟩
    intro q qc p ps ne
    obtain ⟨qm,ql⟩:=Finset.mem_filter.mp qc;obtain ⟨pt,pl⟩:=Finset.mem_filter.mp ps
    apply route p pt q qm _ ne
    exact (show lab q=lab p from ql.trans pl.symm) ▸ holds q (ca qm)
  obtain ⟨l,h,ne,pair⟩:=Finset.card_eq_two.mp two
  have apart (U):Disjoint (cut U l) (cut U h):=Finset.disjoint_left.mpr (fun _ a b=>
    ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2))
  have parts (U:Finset V) (ua:U⊆A):(cut U l).card+(cut U h).card=U.card:=by
    apply labelCutParts lab U l h ne
    intro p pm
    have jp:=pure p (ua pm);rw [pair] at jp
    exact Finset.mem_insert.mp jp |>.imp_right Finset.mem_singleton.mp
  have off (s):((cut C s)\(cut T s)).card≤2:=by
    apply (Finset.card_le_card (t:=C\T) _).trans fr
    intro p pm; obtain ⟨pc,pn⟩:=Finset.mem_sdiff.mp pm
    obtain ⟨cm,cl⟩:=Finset.mem_filter.mp pc
    exact Finset.mem_sdiff.mpr ⟨cm,fun pt=>pn (Finset.mem_filter.mpr ⟨pt,cl⟩)⟩
  have sz:T.card=7:=(taggedCount ho c).trans k
  change C.card≤3
  rw [←parts C ca]
  exact clearBoundPair (act l) (act h) (fun _ qm=>mem_sameColor.mpr (coreMem.mp qm).1)
    (fun _ ym=>mem_sameColor.mpr (coreMem.mp ym).1) aa bb e
    ((Finset.filter_subset _ _).trans ta) ((Finset.filter_subset _ _).trans ta)
    ((Finset.filter_subset _ _).trans ca) ((Finset.filter_subset _ _).trans ca) (apart T)
    (BlockBudget.square15Degrees K c aa bb e).2 ((parts T ta).trans sz) (off _) (off _)
end Cached8101.Cross
#print axioms Cached8101.Cross.anchorCount
