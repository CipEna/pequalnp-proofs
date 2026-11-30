import PEqualNP.Research.L_meta_8101.L_meta_8101_P13PairedBounds
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
attribute [local irreducible] near core pureSigns vertices
set_option maxHeartbeats 1400000
noncomputable abbrev Shore (K:Candidate) (f:V→OperandId 20) (c:Bool):=
  FringeView (tagged f c) (tagged f (!c)) (fringe K f c) (fringe K f (!c))
def patternSix {K f c} (F:Shore K f c):Prop:=Fringe.bin F=⟨2,2,0⟩
theorem sixPaired {K f S c D} (C:State K f S c 6 10 10 2 2 0 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    D=⟨4,4,4,3⟩ ∧ ∃F:Shore K f c,patternSix F:=by
  have mem:=sixTwoState C e
  have facts:=of_decide_eq_true (List.all_eq_true.mp (show sixLeft.all (fun d=>decide (d.x<6 ∧ d.y<6 ∧ d.w<4 ∧ ¬TripleBand 4 d ∧ ¬TripleBand 4 d.flip))=true by decide +kernel) D mem)
  obtain ⟨F⟩:=getFringeView C facts.1
  obtain ⟨G⟩:=getFringeView C.flip (show D.flip.x<6 from facts.2.1)
  have gg:Nonempty (FringeView (tagged f (!c)) (tagged f c) (fringe K f (!c)) (fringe K f c)):=by
    simpa only [Shore,Bool.not_not] using (show Nonempty (Shore K f (!c)) from ⟨G⟩)
  obtain ⟨G⟩:=gg
  have kt (d):(tagged f d).card=6:=(taggedCount C.owns d).trans C.shared
  have j (d) (h:(core K.A K.B d).card=10):(fringe K f d).card=4:=by
    unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore C.owns C.prefers d),h,kt]
  have rev:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e
  have ac (d) (aa:(core K.A K.B d).card=10) (bb:(core K.A K.B (!d)).card=10)
      (ed:edges (core K.A K.B d) (core K.A K.B (!d))=15) (out:¬TripleBand (10-(paired f).card) (actual K f d))
      {T M J} (W:Assigned T M J) (t:T⊆tagged f d) (m:M⊆tagged f (!d)) (s):W.a s≤2:=
    noOutsideTriple C.owns C.prefers W.clearPacking (W.clean.trans t) m aa bb ed out s
  have left:=ac c C.leftSize C.rightSize e (by rw [C.allocation,C.shared];exact facts.2.2.2.1) F.D (Finset.Subset.refl _) (Finset.Subset.refl _)
  have right:=ac (!c) C.flip.leftSize C.flip.rightSize rev (by rw [C.flip.allocation,C.shared];exact facts.2.2.2.2) G.D (Finset.Subset.refl _) (by simp only [Bool.not_not];exact Finset.Subset.refl _)
  obtain ⟨col,row⟩:=square15Degrees K c C.leftSize C.rightSize e
  have bound {A B:Finset V} (sub:A⊆B) (v):degree A v≤degree B v:=Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have t:=taggedInCore C.owns C.prefers c
  have m:=taggedInCore C.owns C.prefers (!c)
  have ok:=Fringe.forces F G (kt _) (kt _) D (congrArg Caps.z C.allocation) (congrArg Caps.x C.allocation) (congrArg Caps.y C.allocation)
    (congrArg Caps.w C.allocation) (j _ C.leftSize) (j _ C.rightSize) facts.2.2.1 left right
    (fun p pm=>(bound m p).trans (row p (t pm))) (fun u um=>(bound m u).trans (row u (Finset.mem_sdiff.mp um).1))
    (fun v vm=>(bound t v).trans (col v (m vm))) (fun v vm=>(bound t v).trans (col v (Finset.mem_sdiff.mp vm).1))
  have cut:=sieveSix D _ _ mem ok.1 ok.2.1 ok.2.2
  exact ⟨cut.1,F,cut.2.1⟩
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sixPaired

