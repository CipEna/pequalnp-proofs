import PEqualNP.Research.L_meta_8101.L_meta_8101_P15RawWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ProfileTotals
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ValidRows
namespace Cached8101.Cross
open SixCore (core taggedInCore)
open PrimaryHist
open BlockBudget (actual)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 550000
theorem actualPrimaryWindow (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) (c:Bool):
    let k:=(paired f).card;let v:=(core K.A K.B (!c)).card-k
    PrimaryWindow k (pureSigns K f c).card ((mixed K f c).card+v) ((core K.A K.B c).card-k)
      (actual K f c).z (actual K f c).x:=by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c
  let J:=labelsAll K f c;let P:=pureSigns K f c;let X:=J\P
  let N:=R.n;let H:=ProfileRoute.h K f c;let Vv:=ProfileRoute.v K f c
  let T:=tagged f c;let M:=tagged f (!c);let U:=fringe K f c
  have pj:P⊆J:=fun _ m=>Finset.mem_union_left _ (pureSubsetFree m)
  have extra:X⊆mixed K f c∪unpairedCoreSigns K f c:=by
    intro s sm
    obtain ⟨sj,np⟩:=Finset.mem_sdiff.mp sm
    rcases Finset.mem_union.mp sj with fr|ow
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨fr,np⟩)
    · exact Finset.mem_union_right _ ow
  have unp:=unpairedSize K ho pref c
  have uq:(unpairedCoreSigns K f c).card≤(unpairedVertices K f c).card:=Finset.card_image_le
  have xcount: X.card≤(mixed K f c).card+((core K.A K.B (!c)).card-(paired f).card):=by
    have h:=(Finset.card_le_card extra).trans (Finset.card_union_le _ _)
    omega
  have bound (s):N s≤3:=R.toPacking.groupCapThree s
  have nh (s):N s≤H s:=Finset.card_le_card (R.groupInHeld s)
  have sums:∑s∈J,N s=(paired f).card:=R.toPacking.groupSum.trans (taggedCount ho c)
  have need:=pureNeeds K ho pref c
  have coverage:(paired f).card≤∑s∈P,H s:=(taggedCount ho c).symm.le.trans need.1
  have fr:U.card=(core K.A K.B c).card-(paired f).card:=by unfold U fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho]
  dsimp only
  rw [←fr]
  exact rawWindow J P pj N H Vv _ _ _ _ _ xcount bound nh sums coverage need.2 R.totalCharges
end Cached8101.Cross
#print axioms Cached8101.Cross.actualPrimaryWindow
