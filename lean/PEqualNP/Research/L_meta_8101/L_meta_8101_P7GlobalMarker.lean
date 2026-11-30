import PEqualNP.Research.L_meta_8101.L_meta_8101_P7MarkerBudget
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PlaneMoments
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 650000
private theorem heldSector (K : Candidate) (c : Bool) (s) : held K c s⊆sector K c s := by
  intro p pm
  obtain ⟨pd,ps⟩ := Finset.mem_inter.mp pm
  exact Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr (coreMem.mp pd).1⟩

/-- Across both shores one mixed sign costs at most five marked vertices.
If it marks five on one side and also marks the opposite side, a full
pencil of holders and a disjoint full pencil of omissions must meet. -/
theorem markerFive (K : Candidate) {f : V→OperandId 20} {c s} (sm : s∈mixed K f c) :
    (marker K c s).card+(marker K (!c) s).card≤5 := by
  classical
  have side {d} (ms : s∈mixed K f d) :
      (marker K d s).card≤5 ∧
      (2≤(marker K d s).card → (marker K (!d) s).card≤1) ∧
      (5≤(marker K d s).card → (marker K (!d) s).card=0) := by
    have pair : s∈freeFor K f d ∧ s∉pureSigns K f d := Finset.mem_sdiff.mp ms
    obtain ⟨sf,np⟩ := pair
    obtain ⟨mh,mo⟩ := markerBounds K d s
    obtain ⟨bh,bo⟩ := markerBounds K (!d) s
    refine ⟨?_,?_,?_⟩
    · by_cases nz : (omissions K d s).Nonempty
      · obtain ⟨y,_,sub⟩ := oneOmitPencil K (Finset.mem_sdiff.mp sf).1 np nz
        exact mo.trans ((Finset.card_le_card sub).trans_eq (nearFive y))
      · rw [Finset.not_nonempty_iff_eq_empty.mp nz,Finset.card_empty] at mo; omega
    · intro two
      by_contra! high
      have count := Finset.card_le_card (heldSector K (!d) s)
      have z := doubleOmitCap K (d:=d) (s:=s) (by omega)
      omega
    · intro five
      by_contra! rest
      obtain ⟨u,uh⟩ := Finset.card_pos.mp (show 0<(held K (!d) s).card by omega)
      obtain ⟨v,vo⟩ := Finset.card_pos.mp (show 0<(omissions K (!d) s).card by omega)
      have hu : u∈core K.A K.B (!d) ∧ u∈vertices K.A K.B s := Finset.mem_inter.mp uh
      have vc : v∈core K.A K.B (!d) := (Finset.mem_filter.mp vo).1
      have uc := (coreMem.mp hu.1).1; have vcol := (coreMem.mp vc).1
      have ne : u≠v := fun e => omissionAbsent vo (e ▸ hu.2)
      have os : omissions K d s⊆near u := fun _ h => omissionPencil uc hu.2 h
      have hs : held K d s⊆near v := by
        intro p pm
        have ps := heldSector K d s pm
        have opp : p∈sector K (!(!d)) s := by simpa only [Bool.not_not] using ps
        exact (Finset.mem_filter.mp vo).2.2.2 opp
      have eo : omissions K d s=near u := Finset.eq_of_subset_of_card_le os (by rw [nearFive]; omega)
      have eh : held K d s=near v := Finset.eq_of_subset_of_card_le hs (by rw [nearFive]; omega)
      obtain ⟨p,pm⟩ := planeMeet u v ne (uc.trans vcol.symm)
      obtain ⟨pu,pv⟩ := Finset.mem_inter.mp pm
      exact omissionAbsent (eo ▸ pu) (Finset.mem_inter.mp (show p∈held K d s from eh ▸ pv)).2
  have l := side sm
  have r := side (d:=!c) (by rw [mixed_swap K f c]; exact sm)
  simp only [Bool.not_not] at r
  omega

theorem globalMarkers (K : Candidate) (f : V→OperandId 20) (c) :
    mixCost K f c+mixCost K f (!c)≤5*(mixed K f c).card := by
  have z := Finset.sum_le_sum (s:=mixed K f c) (fun _ sm => markerFive K sm)
  simpa only [mixCost,mixed_swap K f c,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm 5] using z

/-- Charge losses due to unpaired owners to their actual crossing
incidences. This applies at every core size. -/
theorem survivingTags (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (c) :
    (paired f).card≤(cleanTags K f c).card+mixCost K f c+
      edges (core K.A K.B c) (core K.A K.B (!c) \ tagged f (!c)) := by
  classical
  let U := core K.A K.B (!c) \ tagged f (!c)
  let A := core K.A K.B c
  have own := Finset.card_biUnion_le (s:=U) (t:=fun q => near q ∩ A)
  simp only [intersections] at own
  change _≤edges A U at own
  have marks := Finset.card_biUnion_le (s:=mixed K f c) (t:=marker K c)
  change _≤mixCost K f c at marks
  have lim := Finset.card_union_le ((mixed K f c).biUnion (marker K c)) (U.biUnion fun y => near y ∩ A)
  change (lost K f c).card≤_ at lim
  have part := Finset.card_sdiff_add_card_inter (tagged f c) (lost K f c)
  have le := Finset.card_le_card (Finset.inter_subset_right : tagged f c ∩ lost K f c⊆lost K f c)
  change (cleanTags K f c).card+_= _ at part
  have k := taggedCount ho c
  change _≤_+_+edges A U
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.globalMarkers
#print axioms Cached8101.Cross.survivingTags

