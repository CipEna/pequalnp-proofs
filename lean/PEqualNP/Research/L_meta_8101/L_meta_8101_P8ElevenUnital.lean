import PEqualNP.Research.L_meta_8101.L_meta_8101_P8PartialCut
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8PartialLabels
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 650000
theorem completeTangentSet {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=9) (e : edges A B=11)
    (profile : ∀y∈sameColor (!c),degree A y=1 ∨ degree A y=3) :
    ∃z, ∃D : Tangents A (insert z B), (B \ A.image D.t).card≤1 := by
  classical
  let L:=sameColor (!c)
  have all (y) (ym : y∈L) : degree A y+2*(if degree A y=1 then 1 else 0)=3 := by
    rcases profile y ym with h|h <;> simp [h]
  have counts (S : Finset V) (sub : S⊆L) :
      edges A S+2*(S.filter (fun y => degree A y=1)).card=S.card*3 := by
    have sum:=Finset.sum_congr rfl (fun y ym => all y (sub ym))
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.card_filter,Finset.sum_const,smul_eq_mul] at sum
    exact sum
  have n:=counts L (Finset.Subset.refl _)
  have m:=counts B bp
  have full : L.card=21:=(by decide : ∀d,(sameColor d).card=21) _
  have mass : edges A L=5*A.card:=total ap
  have outside : ¬L.filter (fun x => degree A x=1)⊆B.filter (fun x => degree A x=1) := by
    intro sub; have le:=Finset.card_le_card sub; omega
  obtain ⟨z,zm,notB⟩:=Finset.not_subset.mp outside
  obtain ⟨zc,zd⟩:=Finset.mem_filter.mp zm
  have zb : z∉B:=fun h => notB (Finset.mem_filter.mpr ⟨h,zd⟩)
  have b' : (insert z B).card=10:=by rw [Finset.card_insert_of_notMem zb,b]
  have e' : edges A (insert z B)=12:=by unfold edges; rw [Finset.sum_insert zb]; change degree A z+edges A B=12; omega
  obtain ⟨D⟩:=actualTangents ap (Finset.insert_subset zc bp) a b' e'
  have ii : A.image D.t⊆insert z B:=Finset.image_subset_iff.mpr D.inside
  have rem:=Finset.card_sdiff_add_card_eq_card ii
  rw [Finset.card_image_of_injOn D.inj] at rem
  have sub : B \ A.image D.t⊆insert z B \ A.image D.t:=Finset.sdiff_subset_sdiff_left _ (Finset.subset_insert _ _)
  have less:=Finset.card_le_card sub
  exact ⟨z,D,by omega⟩

theorem unitalElevenImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=11)
    (prof : ∀y∈sameColor (!c),degree (core K.A K.B c) y=1 ∨ degree (core K.A K.B c) y=3)
    (one : frequency (core K.A K.B c) (core K.A K.B (!c)) 3=1) : False := by
  have ap : core K.A K.B c⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : core K.A K.B (!c)⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  obtain ⟨z,D,rare⟩:=completeTangentSet ap bp a b e prof
  have k:=unitalCoreBudget K ho pref a prof one.le
  have two:=oneHighNeedsTwo K ho pref (c:=!c) (by simpa only [Bool.not_not] using a)
    (by simpa only [Bool.not_not] using prof) (by simpa only [Bool.not_not] using one)
  simp only [Bool.not_not] at two
  obtain ⟨_,_,aligned⟩:=partialTagBalance K ho pref z D b (by omega) two
  exact partialTangentImpossible K ho pref (Finset.subset_insert _ _) D rare aligned
end Cached8101.Cross
#print axioms Cached8101.Cross.unitalElevenImpossible
