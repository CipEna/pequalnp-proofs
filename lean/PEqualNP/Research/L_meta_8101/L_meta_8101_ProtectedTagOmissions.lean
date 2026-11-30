import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedUniquePure
import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveOmissionBounds
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core paired vertices near
noncomputable def protectedTags (f : V → OperandId 20) (c : Bool) :=
  tagged f c \ (sameColor (!c) \ tagged f (!c)).biUnion near
noncomputable def signature (K : Candidate) (f : V → OperandId 20) (c : Bool) (p : V) :=
  positions K.A K.B p ∩ pureSigns K f c
noncomputable def residual (K : Candidate) (f : V → OperandId 20) (c : Bool) (p : V) :=
  ((positions K.A K.B p).erase (f p)) \ pureSigns K f c
theorem protectedCount (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (c : Bool) :
    (paired f).card ≤ (protectedTags f c).card + 5*(21-(paired f).card) := by
  classical
  let U := sameColor (!c) \ tagged f (!c)
  have sub : tagged f (!c) ⊆ sameColor (!c) := Finset.filter_subset _ _
  have n := Finset.card_sdiff_add_card_eq_card sub
  rw [taggedCount ho,(by decide : ∀ d,(sameColor d).card=21) (!c)] at n
  have cap : (U.biUnion near).card ≤ U.card*5 := Finset.card_biUnion_le_card_mul U near 5 (fun y _ => (nearFive y).le)
  have sp := Finset.card_sdiff_add_card_inter (tagged f c) (U.biUnion near)
  have le : (tagged f c ∩ U.biUnion near).card ≤ (U.biUnion near).card := Finset.card_le_card Finset.inter_subset_right
  rw [taggedCount ho] at sp
  change U.card + _ = 21 at n
  change _ ≤ (tagged f c \ U.biUnion near).card+_
  omega

theorem sigBudget (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c p} (ph : p∈protectedTags f c) :
    1 ≤ (signature K f c p).card ∧ (residual K f c p).card + (signature K f c p).card ≤ 3 := by
  classical
  have pt := (Finset.mem_sdiff.mp ph).1
  obtain ⟨s,sm,_,ps⟩ := corePureSign K ho (taggedInCore ho pref c pt)
  have nz : (signature K f c p).Nonempty := ⟨s,Finset.mem_inter.mpr ⟨mem_positions.mpr (Finset.mem_inter.mp ps).1,sm⟩⟩
  have own : f p ∉pureSigns K f c := fun h => memUnused.mp (Finset.mem_filter.mp h).1 p rfl
  let X := positions K.A K.B p
  let Q := pureSigns K f c
  have eq : X.erase (f p) ∩ Q = signature K f c p := by
    ext x
    constructor
    · intro h; obtain ⟨z,y⟩ := Finset.mem_inter.mp h; exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp z).2,y⟩
    · intro h; obtain ⟨z,y⟩ := Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => own (e ▸ y),z⟩,y⟩
  have sp := Finset.card_sdiff_add_card_inter (X.erase (f p)) Q
  rw [eq] at sp
  have er := Finset.card_erase_add_one (show f p∈X from mem_positions.mpr (ho p).1)
  have cap : X.card≤4 := positions_card K.disjoint K.width p
  exact ⟨Finset.card_pos.mpr nz,by change ((X.erase (f p)) \ Q).card+_≤3; omega⟩

theorem protectedOmitCap (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c p} (pt : p∈tagged f c)
    {s} (chosen : s∈residual K f c p) : (protectedTags f c ∩ omissions K c s).card≤1 := by
  classical
  obtain ⟨sm,np⟩ := Finset.mem_sdiff.mp chosen
  obtain ⟨nf,sp⟩ := Finset.mem_erase.mp sm
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have dst := backupSignDestination K ho pref pc (mem_positions.mp sp) nf
  by_cases two : 2≤(sector K (!c) s).card
  · exact (Finset.card_le_card Finset.inter_subset_right).trans (doubleOmitCap K two)
  have find : ∃ y∈sector K (!c) s, y∉tagged f (!c) := by
    rcases Finset.mem_union.mp dst with free|used
    · have unused := (Finset.mem_sdiff.mp free).1
      have some : (sector K (!c) s).Nonempty := by
        by_contra no
        apply np
        refine Finset.mem_filter.mpr ⟨unused,⟨p,mem_positions.mp sp⟩,fun z zm => ?_⟩
        apply mem_sameColor.mpr
        by_contra off
        exact no ⟨z,Finset.mem_inter.mpr ⟨zm,mem_sameColor.mpr (boolOpposite (Ne.symm off))⟩⟩
      obtain ⟨y,ym⟩ := some
      have yc := mem_sameColor.mp (Finset.mem_inter.mp ym).2
      refine ⟨y,ym,fun tag => tightTagCannotOwnUnused K ho pref tight tag unused ⟨(Finset.mem_inter.mp ym).1,?_⟩⟩
      intro z zm col
      exact Finset.card_le_one.mp (by omega : (sector K (!c) s).card≤1) z
        (Finset.mem_inter.mpr ⟨zm,mem_sameColor.mpr (col.trans yc)⟩) y ym
    · obtain ⟨y,ym,eq⟩ := Finset.mem_image.mp used
      obtain ⟨yd,yt⟩ := Finset.mem_sdiff.mp ym
      exact ⟨y,Finset.mem_inter.mpr ⟨eq ▸ (ho y).1,mem_sameColor.mpr (coreMem.mp yd).1⟩,yt⟩
  obtain ⟨y,ym,no⟩ := find
  have empty : protectedTags f c ∩ omissions K c s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hit
    obtain ⟨qh,om⟩ := Finset.mem_inter.mp hit
    exact (Finset.mem_sdiff.mp qh).2 (Finset.mem_biUnion.mpr
      ⟨y,Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ym).2,no⟩,
      near_mem.mpr (near_mem.mp ((Finset.mem_filter.mp om).2.2.2 ym)).symm⟩)
  rw [empty]; decide
end Cached8101.Restricted
#print axioms Cached8101.Restricted.protectedOmitCap
