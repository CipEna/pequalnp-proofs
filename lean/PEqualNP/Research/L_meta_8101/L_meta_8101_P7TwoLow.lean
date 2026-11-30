import PEqualNP.Research.L_meta_8101.L_meta_8101_P7LowMatePacking
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns clean cleanTags
set_option maxHeartbeats 500000
private def twoClass (x : Fin 2→Bool) : Bool := x 1 && !(x 0)
private def twoWeight (x : Fin 2→Bool) := (x 0).toNat+(x 1).toNat
private theorem orderTwo : ∀x y : Fin 2→Bool,twoClass x=twoClass y → twoWeight x≤twoWeight y → ∀i,x i=true → y i=true := by decide
private theorem twoChainCard {α : Type} [DecidableEq α] (T : Finset α) (sig : α→Fin 2→Bool)
    (n : Nat) (limit : ∀p∈T,∀Y⊆T,(∀q∈Y,∀i,sig p i=true → sig q i=true) → Y.card≤n) :
    T.card≤2*n := by
  classical
  let H (i : Bool) := T.filter (fun p => twoClass (sig p)=i)
  have data {i p} (h : p∈H i) : p∈T ∧ twoClass (sig p)=i := Finset.mem_filter.mp h
  have bound (i) (_ : i∈(Finset.univ : Finset Bool)) : (H i).card≤n := by
    by_cases non : (H i).Nonempty
    · obtain ⟨p,pm,le⟩ := Finset.exists_min_image (H i) (fun p => twoWeight (sig p)) non
      exact limit p (data pm).1 (H i) (fun _ h => (data h).1)
        (fun q qm => orderTwo _ _ ((data pm).2.trans (data qm).2.symm) (le q qm))
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]; exact Nat.zero_le _
  have cover : T⊆Finset.univ.biUnion H := fun p pm => Finset.mem_biUnion.mpr ⟨twoClass (sig p),Finset.mem_univ _,Finset.mem_filter.mpr ⟨pm,rfl⟩⟩
  have sum := (Finset.card_le_card cover).trans (Finset.card_biUnion_le_card_mul Finset.univ H n bound)
  simpa only [Finset.card_univ,Fintype.card_bool] using sum
private theorem twoLetters {α : Type} [DecidableEq α] [Inhabited α] (P : Finset α) (two : P.card≤2) :
    ∃e : Fin 2→α,∀s∈P,∃i,e i=s := by
  classical
  let E : Fin P.card ≃ ↥P := (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe])).symm
  let e (i : Fin 2) : α := if h : i.val<P.card then (E ⟨i.val,h⟩).val else default
  refine ⟨e,fun s sm => ?_⟩
  let j := E.symm ⟨s,sm⟩
  have lt := j.isLt
  refine ⟨⟨j.val,by omega⟩,?_⟩
  simpa only [e,dif_pos lt] using congrArg Subtype.val (E.apply_symm_apply ⟨s,sm⟩)

theorem lowMateTwoCap (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (few : (pureSigns K f c).card≤2) : (lowTags K f c).card≤4 := by
  classical
  obtain ⟨e,onto⟩ := twoLetters _ few
  let sig (p : V) (i : Fin 2) := decide (p∈vertices K.A K.B (e i))
  have data {p} (h : p∈lowTags K f c) : p∈cleanTags K f c ∧ ∃m,color m=(!c) ∧ f m=f p ∧ degree (core K.A K.B c) m≤1 := Finset.mem_filter.mp h
  apply twoChainCard (lowTags K f c) sig 2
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
#print axioms Cached8101.Cross.lowMateTwoCap
