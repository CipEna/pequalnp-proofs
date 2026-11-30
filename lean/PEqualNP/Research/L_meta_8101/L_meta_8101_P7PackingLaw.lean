import PEqualNP.Research.L_meta_8101.L_meta_8101_P7OrderClass
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CleanOrder
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7GlobalMarker
namespace Cached8101.Cross
open SixCore (core)
attribute [local irreducible] pureSigns vertices clean cleanTags
set_option maxHeartbeats 500000
private theorem labelSlots {α : Type} [DecidableEq α] (P : Finset α) (three : P.card≤3) :
    ∃e : Fin 3→Option α,(∀s∈P,∃i,e i=some s) ∧ (∀i,P.card≤ i.val → e i=none) := by
  classical
  let E : Fin P.card ≃ ↥P := (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe])).symm
  let pick (i : Fin 3) : Option α := if h : i.val<P.card then some (E ⟨i.val,h⟩).val else none
  refine ⟨pick,?_,?_⟩
  · intro s sm
    let j := E.symm ⟨s,sm⟩
    have lt := j.isLt
    refine ⟨⟨j.val,by omega⟩,?_⟩
    simpa only [pick,dif_pos lt] using congrArg (fun z : ↥P => some z.val) (E.apply_symm_apply ⟨s,sm⟩)
  · intro i le; simp only [pick,dif_neg (Nat.not_lt.mpr le)]

/-- With one, two or three pure signs, at most three times their number
of clean tagged vertices fit, at every core size. -/
theorem cleanPacking (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (pos : 0<(pureSigns K f c).card) (three : (pureSigns K f c).card≤3) :
    (cleanTags K f c).card≤3*(pureSigns K f c).card := by
  classical
  let P := pureSigns K f c
  obtain ⟨e,onto,dead⟩ := labelSlots P three
  let sig (p : V) (i : Fin 3) := decide (∃s,e i=some s ∧ p∈vertices K.A K.B s)
  have empty (p i) (le : P.card≤(i : Fin 3).val) : sig p i=false := by
    apply decide_eq_false; rintro ⟨s,hs,_⟩; rw [dead i le] at hs; contradiction
  have inclusive {p q} (sub : ∀i,sig p i=true → sig q i=true) : extendsProfile K f c p q := by
    intro s sm ph
    obtain ⟨i,eq⟩ := onto s sm
    have h : sig p i=true := decide_eq_true ⟨s,eq,ph⟩
    have qsig : ∃t,e i=some t ∧ q∈vertices K.A K.B t := of_decide_eq_true (sub i h)
    obtain ⟨t,ts,qt⟩ := qsig
    exact Option.some.inj (ts.symm.trans eq) ▸ qt
  apply chainPacking (cleanTags K f c) sig (⟨P.card,by change P.card≤3 at three; omega⟩ : Fin 4) pos (fun p _ => empty p)
  intro p pm r rm pr Y sub common
  have pair := pairProfileOf K ho pref c p pm r rm pr
  refine (Finset.card_le_card ?_).trans pair
  intro q qm
  obtain ⟨qp,qr,pq,rq⟩ := common q qm
  exact Finset.mem_filter.mpr ⟨(cleanTaggedMembers ho pref (sub qm)).2,qp,qr,inclusive pq,inclusive rq⟩

noncomputable def unpairedEdges (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  edges (core K.A K.B c) (core K.A K.B (!c) \ tagged f (!c))

/-- Both shores draw on the same five-per-mixed-sign budget. -/
theorem packingBudget (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (l : 0<(pureSigns K f c).card ∧ (pureSigns K f c).card≤3)
    (r : 0<(pureSigns K f (!c)).card ∧ (pureSigns K f (!c)).card≤3) :
    2*(paired f).card≤3*((pureSigns K f c).card+(pureSigns K f (!c)).card)+
      5*(mixed K f c).card+unpairedEdges K f c+unpairedEdges K f (!c) := by
  have a := cleanPacking K ho pref l.1 l.2
  have b := cleanPacking K ho pref r.1 r.2
  have x := survivingTags K ho c
  have y := survivingTags K ho (!c)
  have z := globalMarkers K f c
  change _≤_+_+unpairedEdges K f c at x
  change _≤_+_+unpairedEdges K f (!c) at y
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.cleanPacking
#print axioms Cached8101.Cross.packingBudget

