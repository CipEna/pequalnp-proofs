import PEqualNP.Research.L_meta_8101.L_meta_8101_P11JointHolderMass
namespace Cached8101.Cross.FreeRoute
open SixCore (core taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 800000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {R : ProfileRoute K f c} (F : FreeRoute K f c R)
noncomputable def firstHolders (R : ProfileRoute K f c) (p : V) :=
  core K.A K.B c∩vertices K.A K.B (R.toPacking.label p)
noncomputable def secondHolders (p : V) := G K f c (F.label p)∪B K f c (F.label p)
noncomputable def spill (p : V) := F.secondHolders p \ firstHolders R p
theorem spillEq (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {p} (pt : p∈tagged f c) :
    (F.jointHolders p).card=((firstHolders R p).erase p).card+(F.spill p).card := by
  classical
  let H:=firstHolders R p; let U:=F.secondHolders p; let D:=U \ H
  have member : p∈H:=Finset.mem_inter.mpr ⟨taggedInCore ho pref c pt,R.holds p pt⟩
  have same : F.jointHolders p=H.erase p∪D:=by
    ext q
    change q∈(H∪U).erase p ↔ q∈H.erase p∪(U \ H)
    simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro ⟨ne,h|u⟩
      · exact Or.inl ⟨ne,h⟩
      · by_cases h : q∈H; exact Or.inl ⟨ne,h⟩; exact Or.inr ⟨u,h⟩
    · rintro (⟨ne,h⟩|⟨u,no⟩)
      · exact ⟨ne,Or.inl h⟩
      · exact ⟨fun eq => no (eq ▸ member),Or.inr u⟩
  rw [same,Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
    (fun _ qe d => (Finset.mem_sdiff.mp d).2 (Finset.mem_erase.mp qe).2))]
  rfl

theorem spillBudget (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    (∑p∈tagged f c,((firstHolders R p).erase p).card)+(∑p∈tagged f c,(F.spill p).card)≤
      edges (core K.A K.B c) (tagged f (!c)) := by
  classical
  let A:=core K.A K.B c; let T:=tagged f c; let M:=tagged f (!c)
  have eq:=Finset.sum_congr rfl (fun p pt => F.spillEq ho pref pt)
  rw [Finset.sum_add_distrib] at eq
  have each (p) (pt : p∈T) : (F.jointHolders p).card≤degree A (R.toPacking.mate p):=Finset.card_le_card (F.jointSubset ho pref pt)
  have cost:=Finset.sum_le_sum each
  rw [←Finset.sum_image (f:=degree A) R.toPacking.unique] at cost
  have sub : T.image R.toPacking.mate⊆M:=Finset.image_subset_iff.mpr R.toPacking.mates
  exact eq.symm.le.trans (cost.trans (Finset.sum_le_sum_of_subset sub))

theorem saturationContains (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (full : edges (core K.A K.B c) (tagged f (!c))≤∑p∈tagged f c,((firstHolders R p).erase p).card) :
    ∀p∈tagged f c,F.secondHolders p⊆firstHolders R p := by
  classical
  have lim:=F.spillBudget ho pref
  intro p pt
  have one : (F.spill p).card≤∑q∈tagged f c,(F.spill q).card:=Finset.single_le_sum (f:=fun q => (F.spill q).card) (fun _ _ => Nat.zero_le _) pt
  exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (show (F.spill p).card=0 by omega))
end Cached8101.Cross.FreeRoute
#print axioms Cached8101.Cross.FreeRoute.saturationContains
