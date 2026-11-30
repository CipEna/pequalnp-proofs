import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CleanZones
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7ChainCount
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices pureSigns clean cleanTags
set_option maxHeartbeats 500000
private theorem labels {α : Type} [DecidableEq α] (P : Finset α) (three : P.card=3) :
    ∃e : Fin 3→α,∀s∈P,∃i,e i=s := by
  let E : Fin 3 ≃ ↥P := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using three)).symm
  exact ⟨fun i => (E i).val,fun s sm => ⟨E.symm ⟨s,sm⟩,congrArg Subtype.val (E.apply_symm_apply _)⟩⟩
theorem cleanThree (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (cap : PencilCaps K c) (three : (pureSigns K f c).card=3) : (cleanTags K f c).card≤6 := by
  classical
  obtain ⟨e,onto⟩ := labels _ three
  let sig (p : V) (i : Fin 3) := decide (p∈vertices K.A K.B (e i))
  apply chainCard (cleanTags K f c) sig 2
  intro p pt Y sub below
  apply cleanZone K ho pref cap pt (fun q qm => (cleanTaggedMembers ho pref (sub qm)).2)
  intro s sm ph q qm
  obtain ⟨i,rfl⟩ := onto s sm
  have h : sig p i=true := decide_eq_true ph
  exact of_decide_eq_true (below q qm i h)
end Cached8101.Cross
#print axioms Cached8101.Cross.cleanThree
