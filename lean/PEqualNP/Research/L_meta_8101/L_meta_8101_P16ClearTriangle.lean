import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareLayers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12TrianglePacking
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1200000
/-- A saturated tagged degree sum cannot pay the extra edge forced by a three-client clear group. -/
theorem clearTriangleSpill {K f S c} (C:State K f S c 8 9 11 2 3 1 ⟨10,1,3,1⟩)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (pop:∀s∈pureSigns K f c,3≤F.t s) (empty:∀s∈mixed K f c,FreeRoute.g K f c s=0):False:=by
  classical
  let A:=core K.A K.B c;let B:=core K.A K.B (!c);let T:=tagged f c;let M:=tagged f (!c)
  let Y:=fringe K f (!c);let X:=clearOf T Y
  have ta:T⊆A:=taggedInCore C.owns C.prefers c;have mb:M⊆B:=taggedInCore C.owns C.prefers (!c)
  have inside:X⊆T:=Finset.sdiff_subset
  have hold {p} (pm:p∈X):p∈FreeRoute.G K f c (F.label p):=Finset.mem_sdiff.mpr
    ⟨Finset.mem_inter.mpr ⟨inside pm,F.holds p (inside pm)⟩,(Finset.mem_sdiff.mp pm).2⟩
  let D:Packing X M (pureSigns K f c):={
    label:=F.label
    mate:=R.toPacking.mate
    labels:=fun p pm=>by
      by_contra no
      have pos:0<FreeRoute.g K f c (F.label p):=Finset.card_pos.mpr ⟨p,hold pm⟩
      rw [empty _ (Finset.mem_sdiff.mpr ⟨F.labels p (inside pm),no⟩)] at pos
      exact (Nat.lt_irrefl _ pos)
    mates:=fun p pm=>R.toPacking.mates p (inside pm)
    unique:=R.toPacking.unique.mono inside
    cross:=fun p pm q qm eq ne=>F.forces C.owns C.prefers (s:=F.label p) (Finset.mem_filter.mpr ⟨inside pm,rfl⟩)
      (Finset.mem_union_left _ (eq ▸ hold qm)) ne}
  have low (p) (pm:p∈X):2≤degree M p:=by
    have big:=pop _ (D.labels p pm);change 3≤F.t (F.label p) at big
    have need:=F.clearIncoming C.owns C.prefers (hold pm);change 2≤degree (tagged f (!c)) p;omega
  have size:=missedCost T Y
  change T.card≤X.card+(actual K f c).y at size
  have n:T.card=8:=(taggedCount C.owns c).trans C.shared
  rw [n,C.allocation] at size;change 8≤X.card+3 at size
  have exists3:∃s,(D.group s).card=3:=by
    by_contra! none
    have cap (s) (_:s∈pureSigns K f c):(D.group s).card≤2:=by have :=D.groupCapThree s;have :=none s;omega
    have b:=Finset.sum_le_sum cap;rw [D.groupSum,Finset.sum_const,smul_eq_mul,C.pure] at b;omega
  obtain ⟨s,three⟩:=exists3
  have ap:A⊆sameColor c:=fun _ m=>mem_sameColor.mpr (coreMem.mp m).1
  have bp:B⊆sameColor (!c):=fun _ m=>mem_sameColor.mpr (coreMem.mp m).1
  obtain ⟨p,pm,great⟩:=D.tripleSpill ap bp (inside.trans ta) mb three
    (by change 10≤(core K.A K.B (!c)).card;rw [C.rightSize];decide)
    (by change edges (core K.A K.B c) (core K.A K.B (!c))+24<_;rw [e];change 15+24<2*(core K.A K.B c).card+2*(core K.A K.B (!c)).card;rw [C.leftSize,C.rightSize];decide)
  have px:p∈X:=(Finset.mem_filter.mp pm).1
  have eq:B.filter (fun v=>v∈near p)=M.filter (fun v=>v∈near p):=by
    apply Finset.Subset.antisymm _ (Finset.filter_subset_filter _ mb)
    intro v vm;obtain ⟨vb,vh⟩:=Finset.mem_filter.mp vm
    refine Finset.mem_filter.mpr ⟨?_,vh⟩
    by_contra no
    exact (Finset.mem_sdiff.mp px).2 (Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨vb,no⟩,near_mem.mpr (near_mem.mp vh).symm⟩)
  change 2<(B.filter _).card at great;rw [eq] at great
  have all:=Finset.sum_le_sum (s:=X.erase p) (fun v vm=>low v (Finset.mem_erase.mp vm).2)
  rw [Finset.sum_const,smul_eq_mul] at all
  have rest:=Finset.sum_erase_add X (degree M) px
  have cap:edges M X≤edges M T:=edgesMono (Finset.Subset.refl M) inside
  rw [symmetric M T] at cap
  change edges M X≤(actual K f c).z at cap
  rw [C.allocation] at cap;change (∑v∈X,degree M v)≤10 at cap
  have one:=Finset.card_erase_add_one px;change 2<degree M p at great;omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.clearTriangleSpill
