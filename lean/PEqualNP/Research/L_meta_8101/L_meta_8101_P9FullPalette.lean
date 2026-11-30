import PEqualNP.Research.L_meta_8101.L_meta_8101_P9LiveFloor
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices
set_option maxHeartbeats 650000

theorem fullPaletteEnergy (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (full : (core K.A K.B (!c)).card=(paired f).card) {n : Nat} (pos : 0<n)
    (few : (liveLabels K f c).card≤n) (h : Nat) :
    2*h*(paired f).card+h*min 2 ((core K.A K.B c).card-(paired f).card)≤
      edges (core K.A K.B c) (core K.A K.B (!c))+h*(h+1)*n := by
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let T:=tagged f c
  have ta : T⊆A:=taggedInCore ho pref c
  have eq : tagged f (!c)=B:=Finset.eq_of_subset_of_card_le (taggedInCore ho pref _)
    (by rw [taggedCount ho]; exact full.le)
  obtain ⟨D⟩:=actualPalette pos K ho pref c few
  have z:=D.clearEnergy h
  change 2*h*(clearOf T (B \ tagged f (!c))).card+h*min 2 (clearOf (A \ T) (B \ tagged f (!c))).card≤
    edges (clearOf T (B \ tagged f (!c))) (tagged f (!c))+edges (clearOf (A \ T) (B \ tagged f (!c))) (tagged f (!c))+_ at z
  simp only [eq,Finset.sdiff_self,clearOf,Finset.biUnion_empty,Finset.sdiff_empty] at z
  have s:=splitShore ta B
  have t : T.card=(paired f).card:=taggedCount ho _
  rw [Finset.card_sdiff_of_subset ta,t] at z
  change 2*h*(paired f).card+h*min 2 (A.card-(paired f).card)≤edges A B+_
  omega

theorem nineThirteenLive (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) (k : (paired f).card=9) :
    (liveLabels K f (!c)).card=5 ∧ (pureSigns K f c).card=2 ∧ (mixed K f c).Nonempty := by
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have labs:=thirteenLabels K ho pref a b e
  have rev : edges B A=13:=(symmetric B A).trans e
  have lo : 5≤(liveLabels K f (!c)).card := by
    by_contra! small
    have h:=fullPaletteEnergy K ho pref (c:=!c) (by simpa only [Bool.not_not] using a.trans k.symm)
      (n:=4) (by decide) (by omega) 2
    simp only [Bool.not_not,k,b] at h
    change 36+2≤edges B A+24 at h; omega
  have pos : 0<(pureSigns K f c).card := by
    obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f c).card by rw [taggedCount ho,k]; decide)
    obtain ⟨s,sm,_⟩:=corePureSign K ho (taggedInCore ho pref _ xt)
    exact Finset.card_pos.mpr ⟨s,sm⟩
  have live:=(Finset.card_le_card (Finset.filter_subset _ _ : liveLabels K f (!c)⊆freeFor K f (!c)))
  change (liveLabels K f (!c)).card≤(freeFor K f (!c)).card at live
  have parts:=freePartition K f (!c); simp only [Bool.not_not] at parts
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  have two : (pureSigns K f c).card=2:=by omega
  refine ⟨by omega,two,?_⟩
  by_contra empty
  have no:=Finset.not_nonempty_iff_eq_empty.mp empty
  obtain ⟨D⟩:=noMixedPacking K ho pref no
  have up:=Finset.sum_le_sum (s:=pureSigns K f c) (fun j _ => D.groupCapThree j)
  rw [D.groupSum,Finset.sum_const,smul_eq_mul,two] at up
  have us:=unpairedSize K ho pref c
  have cost:=guardLoss (f:=f) (c:=c) (unpairedVertices K f c)
  rw [taggedCount ho,k] at cost
  have col:=(thirteenProfile ap bp a b e).inside
  have edgesCap:=twoPerCol (A:=A) (Z:=unpairedVertices K f c) (fun y ym => col y (Finset.mem_sdiff.mp ym).1)
  have sub:=edgesMono (taggedInCore ho pref c) (Finset.Subset.refl (unpairedVertices K f c))
  change edges (tagged f c) (unpairedVertices K f c)≤edges A (unpairedVertices K f c) at sub
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.fullPaletteEnergy
#print axioms Cached8101.Cross.nineThirteenLive
