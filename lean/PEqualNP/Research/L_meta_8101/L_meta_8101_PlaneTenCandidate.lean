import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCoordinates
namespace Cached8101.Plane21
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core paired near
theorem uniqueConditions (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : 7 ≤ (paired f).card)
    {c j} (unique : pureSigns K f c = {j}) : Conditions (shoreSet c (core K.A K.B c)) := by
  classical
  let D := core K.A K.B c
  have sd : D ⊆ sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  constructor
  · intro p pm
    obtain ⟨v,vm,rv⟩ := Finset.mem_image.mp pm
    obtain ⟨br,ms⟩ := Restricted.pureWitnesses K ho unique vm
    obtain ⟨X,xc,w,cov⟩ := Restricted.chosenPencils K (P := fun a => color a = !c) br vm
      (fun i hi => (ms i hi).elim fun a am => ⟨a,am,mem_sameColor.mp (Finset.mem_inter.mp am).2⟩)
    by_cases ex : X.Nonempty
    · obtain ⟨l,lx⟩ := ex
      obtain ⟨a,b,h⟩ := expandTriple sd (fun z zx => mem_sameColor.mpr (xc z zx)) w lx cov
      exact ⟨_,a,b,rv ▸ h⟩
    · refine ⟨0,0,0,fun q qm => .inl ?_⟩
      by_contra ne
      have wrong : P c q ≠ v := fun e => ne ((deP c q).symm.trans ((congrArg (dp c) e).trans rv))
      obtain ⟨z,zx,_⟩ := Finset.mem_biUnion.mp (cov (Finset.mem_erase.mpr ⟨wrong,onShore sd qm⟩))
      exact ex ⟨z,zx⟩
  · have k := taggedCount ho c
    obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq (show 7 ≤ (tagged f c).card by omega)
    let E := T.orderIsoOfFin sz
    let u (i : Fin 7) : V := (E i).val
    have tg (i) : u i ∈ tagged f c := sub (E i).property
    have uc (i) : color (u i)=c := mem_sameColor.mp (Finset.mem_filter.mp (tg i)).1
    have ei : Function.Injective u := fun _ _ h => E.injective (Subtype.ext h)
    let data (i) := uniquePureCover K ho pref unique (tg i)
    let X (i) := (data i).choose
    have dataX (i) : X i ⊆ sameColor (!c) ∧ (X i).card ≤ 3 ∧ D.erase (u i) ⊆ (X i).biUnion near ∧
        ∃ l ∈ X i, color l = !c ∧ f l=f (u i) := (data i).choose_spec
    let m (i) := (dataX i).2.2.2.choose
    have spec (i) : m i∈X i ∧ color (m i)=!c ∧ f (m i)=f (u i) := (dataX i).2.2.2.choose_spec
    let U (i : Fin 7) := dp c (u i)
    let M (i : Fin 7) := dl c (m i)
    have bu (i) : P c (U i)=u i := backP c _ (uc i)
    have bm (i) : L c (M i)=m i := backL c _ (spec i).2.1
    have iu : Function.Injective U := fun i j e => ei ((bu i).symm.trans ((congrArg (P c) e).trans (bu j)))
    have im : Function.Injective M := by
      intro i j e
      have eq := (bm i).symm.trans ((congrArg (L c) e).trans (bm j))
      exact ei (sameOwnerInjective ho ((uc i).trans (uc j).symm) ((spec i).2.2.symm.trans ((congrArg f eq).trans (spec j).2.2)))
    refine ⟨⟨U,iu⟩,⟨M,im⟩,fun i => ?_⟩
    have dm : u i∈D := taggedInCore ho pref c (tg i)
    have mt : m i∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr (spec i).2.1,
      (spec i).2.2.symm ▸ (Finset.mem_filter.mp (tg i)).2⟩
    have d3 := matchedPencilThree K ho pref tight seven unique mt
    let W := (shoreSet c D).filter fun q => inc q (M i)
    have subW : W.image (P c) ⊆ near (m i) ∩ D := by
      intro z hz
      obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨qd,qt⟩ := Finset.mem_filter.mp qm
      exact Finset.mem_inter.mpr ⟨bm i ▸ (planeEncoding c q _).mp qt,onShore sd qd⟩
    have upper := (Finset.card_le_card subW).trans d3
    rw [Finset.card_image_of_injective _ (Pinj c)] at upper
    exact ⟨Finset.mem_image_of_mem _ dm,upper,expandTriple sd (dataX i).1 (dataX i).2.1 (spec i).1 (dataX i).2.2.1⟩
end Cached8101.Plane21
#print axioms Cached8101.Plane21.uniqueConditions
