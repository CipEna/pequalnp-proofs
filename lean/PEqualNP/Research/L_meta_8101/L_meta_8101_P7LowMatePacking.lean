import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CleanOrder
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7ChainCount
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7Histograms
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns clean cleanTags
set_option maxHeartbeats 500000
noncomputable def lowTags (K : Candidate) (f : V→OperandId 20) (c : Bool) : Finset V := by
  classical
  exact (cleanTags K f c).filter fun p => ∃m,color m=(!c) ∧ f m=f p ∧ degree (core K.A K.B c) m≤1
private theorem letters {α : Type} [DecidableEq α] [Inhabited α] (P : Finset α) (three : P.card≤3) :
    ∃e : Fin 3→α,∀s∈P,∃i,e i=s := by
  classical
  let E : Fin P.card ≃ ↥P := (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe])).symm
  let e (i : Fin 3) : α := if h : i.val<P.card then (E ⟨i.val,h⟩).val else default
  refine ⟨e,fun s sm => ?_⟩
  let j := E.symm ⟨s,sm⟩
  have lt := j.isLt
  refine ⟨⟨j.val,by omega⟩,?_⟩
  simpa only [e,dif_pos lt] using congrArg Subtype.val (E.apply_symm_apply ⟨s,sm⟩)

/-- With at most three pure labels, at most six surviving tags have
partners of crossing degree at most one. -/
theorem lowMateCap (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (few : (pureSigns K f c).card≤3) : (lowTags K f c).card≤6 := by
  classical
  obtain ⟨e,onto⟩ := letters _ few
  let sig (p : V) (i : Fin 3) := decide (p∈vertices K.A K.B (e i))
  have data {p} (h : p∈lowTags K f c) : p∈cleanTags K f c ∧ ∃m,color m=(!c) ∧ f m=f p ∧ degree (core K.A K.B c) m≤1 := Finset.mem_filter.mp h
  apply chainCard (lowTags K f c) sig 2
  intro p pt Y sub below
  obtain ⟨tag,m,mc,mp,d⟩ := data pt
  have cv := profilePencil K ho pref tag mc mp (Y:=Y)
    (fun _ h => (cleanTaggedMembers ho pref (data (sub h)).1).2) (by
      intro s sm ph q qm
      obtain ⟨i,rfl⟩ := onto s sm
      have h : sig p i=true := decide_eq_true ph
      exact of_decide_eq_true (below q qm i h))
  have lim := (Finset.card_le_card cv).trans ((intersections _ _).le.trans d)
  rw [Finset.card_erase_eq_ite] at lim
  split at lim <;> omega
end Cached8101.Cross
#print axioms Cached8101.Cross.lowMateCap

