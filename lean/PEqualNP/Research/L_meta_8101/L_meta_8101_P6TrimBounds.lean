import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TrimRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixMatePencil
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6FrameLocalization
namespace Cached8101.TrimSix
open RecipSix (P M A mate line Diagram)
open SixCore (core coreMem taggedInCore)
open Restricted
open PeerSix (pull pullMem pullCard)
attribute [local irreducible] core vertices near omissions secondary PeerSix.pull
variable {K : Candidate} {f : V→OperandId 20} {c} {C : Codes K f c}
def thinP (C : Codes K f c) := C.s.z 0∈secondary K f c C.fr.j ∧ (sector K c (C.s.z 0)).card≤1
theorem inactiveLast (ho : ∀v,Owns K.A K.B v (f v)) (sk : (paired f).card=6)
    (many : 2≤(pureSigns K f c).card) : C.s.z 1∉secondary K f c C.fr.j := by
  intro hm
  have zero := C.s.firstActive ⟨_,hm⟩
  have count := secondaryCount K ho C.fr
  have eq := Finset.card_le_one.mp (show (secondary K f c C.fr.j).card≤1 by omega) _ zero _ hm
  exact (by decide : (0:Fin 2)≠1) (C.s.injZ eq)
theorem extraCap (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (a : 9 ≤ (core K.A K.B c).card) (b : (core K.A K.B (!c)).card=8)
    (thin : thinP C) {p} (pd : p∈core K.A K.B (!c) \ tagged f (!c)) : (omissions K (!c) (f p)).card≤1 := by
  have pc := (coreMem.mp (Finset.mem_sdiff.mp pd).1).1
  have pool := poolSizeBound K ho pref c
  have max := oneThinInFive K ho pref (c:=c) (by omega) (by
    have unique : (pureSigns K f (!c)).card=1 := by rw [C.fr.unique,Finset.card_singleton]
    omega)
  obtain ⟨sq,sw⟩ := thin
  have np : C.s.z 0∉pureSigns K f (!c) := fun h => C.s.distinct 0 (Finset.mem_singleton.mp (C.fr.unique ▸ h))
  have zm : C.s.z 0∈activePool K f c := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨C.s.unused 0,np⟩)
  have fm : f p∈activePool K f c := Finset.mem_union_right _ (Finset.mem_image_of_mem f pd)
  have wide : 2≤(sector K c (f p)).card := by
    by_contra! h
    have eq := Finset.card_le_one.mp max _ (Finset.mem_filter.mpr ⟨fm,by omega⟩) _ (Finset.mem_filter.mpr ⟨zm,sw⟩)
    exact memUnused.mp (C.s.unused 0) _ eq
  exact doubleOmitCap K (by simpa only [Bool.not_not] using wide)
theorem missingGeometry (ho : ∀v,Owns K.A K.B v (f v)) (sk : (paired f).card=6)
    (many : 2≤(pureSigns K f c).card) : used C 4=∅ ∧ omitted C 4=∅ := by
  have ne := inactiveLast (C:=C) ho sk many
  have eq : label C 4=C.s.z 1 := lz C 1
  have off : ¬eligible C 4 := by intro h; rcases h with lt|sm; exact (by decide : ¬(4:A).val<3) lt; exact ne (eq ▸ sm)
  classical
  exact ⟨by simp only [used,if_neg off],by simp only [omitted,eq,if_neg ne]⟩
theorem boundSpecial (C : Codes K f c) : (omitted C 3).card≤5 := by
  rw [omitted,show label C 3=C.s.z 0 from lz C 0]; split
  · rename_i sq
    by_cases pos : (omissions K (!c) (C.s.z 0)).Nonempty
    · have np : C.s.z 0∉pureSigns K f (!c) := fun h => C.s.distinct 0 (Finset.mem_singleton.mp (C.fr.unique ▸ h))
      obtain ⟨y,_,sub⟩ := oneOmitPencil K (C.s.unused 0) np pos
      exact (Finset.card_le_card sub).trans_eq (nearFive y)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp pos,Finset.card_empty,Nat.zero_le]
  · simp
theorem boundSpare (C : Codes K f c) (z : Fin 2) (wide : z≠0 ∨ ¬thinP C) : (omitted C (aux z)).card≤1 := by
  rw [omitted,lz]; split
  · rename_i sq
    rcases wide with ne|no
    · exact C.s.wide _ ne sq
    · by_cases z0 : z=0
      · subst z
        have w : 2≤(sector K c (C.s.z 0)).card := by by_contra! h; exact no ⟨sq,by omega⟩
        exact doubleOmitCap K (by simpa only [Bool.not_not] using w)
      · exact C.s.wide _ z0 sq
  · simp
theorem coreOf (I : Rows C) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (m : M) : vertex I m∈core K.A K.B c := by
  dsimp only [vertex]; split
  · exact taggedInCore ho pref c (I.mt _)
  · exact (Finset.mem_sdiff.mp (C.subset (C.w _).property)).1
theorem specialCross (I : Rows C) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (m : M) :
    (m.val<6 ∨ ¬pull I.p (omitted C 3)⊆pull I.p (near (vertex I m))) →
    (pull I.p (near (vertex I m)) ∩ pull I.p (omitted C 3)).card≤1 := by
  classical
  intro cond
  let X := near (vertex I m) ∩ omitted C 3
  have sub : ((pull I.p (near (vertex I m)) ∩ pull I.p (omitted C 3)).image I.p)⊆X := by
    intro v vm; obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp vm
    exact Finset.mem_inter.mpr ⟨pullMem.mp (Finset.mem_inter.mp qm).1,pullMem.mp (Finset.mem_inter.mp qm).2⟩
  have raw : X.card≤1 := by
    change (near (vertex I m) ∩ omitted C 3).card≤1
    have eq : label C 3=C.s.z 0 := lz C 0
    unfold omitted; rw [eq]; split
    · rename_i sq
      rcases cond with tag|off
      · rw [Finset.inter_comm]
        simpa only [vertex,dif_pos tag] using NineAxes.crossOmissions K ho pref tight C.fr sq (I.mt ⟨m.val,tag⟩)
      · have nsub : ¬ omissions K (!c) (C.s.z 0) ⊆ near (vertex I m) := by
          intro yes
          apply off
          intro q h
          apply pullMem.mpr
          apply yes
          simpa only [omitted,eq,if_pos sq] using pullMem.mp h
        have pos : (omissions K (!c) (C.s.z 0)).Nonempty := by
          by_contra no
          exact nsub (by rw [Finset.not_nonempty_iff_eq_empty.mp no]; exact Finset.empty_subset _)
        have np : C.s.z 0∉pureSigns K f (!c) := fun h => C.s.distinct 0 (Finset.mem_singleton.mp (C.fr.unique ▸ h))
        obtain ⟨y,_,ys⟩ := oneOmitPencil K (C.s.unused 0) np pos
        have ne : vertex I m≠y := fun e => nsub (e ▸ ys)
        exact (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl ys)).trans (commonSmall _ _ ne)
    · simp
  simpa only [Finset.card_image_of_injective _ I.injP] using (Finset.card_le_card sub).trans raw
end Cached8101.TrimSix
#print axioms Cached8101.TrimSix.extraCap
#print axioms Cached8101.TrimSix.specialCross
