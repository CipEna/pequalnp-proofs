import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TrimBounds
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6LowSigns
namespace Cached8101.TrimSix
open RecipSix (P M A mate line Diagram)
open SixCore (core coreMem taggedInCore)
open Restricted
open PeerSix (pull pullMem pullCard)
attribute [local irreducible] core vertices near omissions secondary PeerSix.pull
variable {K : Candidate} {f : V→OperandId 20} {c} {C : Codes K f c} (I : Rows C)
theorem codeIndex {p s} (pd : p∈core K.A K.B (!c)) (ph : p∈vertices K.A K.B s) (h : s∈secondary K f c C.fr.j ∪ (core K.A K.B c \ tagged f c).image f) :
    ∃i : A,label C i=s ∧ eligible C i := by
  rcases Finset.mem_union.mp h with sq|ownSide
  · obtain ⟨z,ze⟩ := C.s.allZ _ sq
    have eq := (lz C z).trans ze
    exact ⟨aux z,eq,.inr (eq ▸ sq)⟩
  · obtain ⟨u,um,ue⟩ := Finset.mem_image.mp ownSide
    let i := C.w.symm ⟨u,C.covers _ pd _ um (ue ▸ ph)⟩
    have w : (C.w i).val=u := congrArg Subtype.val (C.w.apply_symm_apply _)
    exact ⟨own i,(lu C i).trans ((congrArg f w).trans ue),.inl i.isLt⟩
theorem slots (ho : ∀v,Owns K.A K.B v (f v)) (p : P) :
    (Finset.univ.filter fun i => I.p p∈used C i).card≤2 := by
  classical
  let H := ((positions K.A K.B (I.p p)).erase (f (I.p p))).erase C.fr.j
  have bound : H.card≤2 := twoSpares K (mem_positions.mpr (ho _).1) (mem_positions.mpr (C.fr.big (I.point p))) (memUnused.mp (Finset.mem_sdiff.mp C.fr.dest).1 _)
  let X := Finset.univ.filter fun i => I.p p∈used C i
  have sub : X.image (label C)⊆H := by
    intro s sm
    obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp sm
    have held := usedHit C (Finset.mem_filter.mp im).2
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,mem_positions.mpr held⟩⟩
    · unfold label; split
      · exact memUnused.mp (Finset.mem_sdiff.mp C.fr.dest).1 _
      · exact C.s.distinct _
    · unfold label; split
      · exact NineLow.outsideOwner (C.subset (C.w _).property) (coreMem.mp (I.point p)).1
      · exact (memUnused.mp (C.s.unused _) _).symm
  simpa only [Finset.card_image_of_injective _ (linj C ho)] using (Finset.card_le_card sub).trans bound
theorem deletion (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (p q : P) (ne : p≠q) :
    (if p.val<6 then I.p q∈near (vertex I (mate p)) else I.p q∈omissions K (!c) (f (I.p p))) ∨
    ∃i : A,I.p p∈used C i ∧ I.p q∉used C i ∧ (if i.val<3 then I.p q∈near (vertex I (line i)) else I.p q∈omitted C i) := by
  classical
  obtain ⟨s,sp,om⟩ := localOmission K (coreMem.mp (I.point p)).1 (I.point q) (I.injP.ne ne.symm)
  have sj : s≠C.fr.j := fun e => omissionAbsent om (e ▸ C.fr.big (I.point q))
  by_cases ownS : s=f (I.p p)
  · apply Or.inl
    split
    · rename_i hp
      have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.mt ⟨p.val,hp⟩)).1
      exact lm I p hp ▸ omissionPencil (by simpa only [Bool.not_not] using mc) (ownS ▸ I.partner ⟨p.val,hp⟩ ▸ (ho _).1) om
    · exact ownS ▸ om
  have dest := backupSignDestination K ho pref (coreMem.mp (I.point p)).1 (mem_positions.mp sp) ownS
  simp only [unpairedCoreSigns,Bool.not_not] at dest
  rcases Finset.mem_union.mp dest with free|ownSide
  · have sq : s∈secondary K f c C.fr.j := by unfold secondary; exact Finset.mem_erase.mpr ⟨sj,free⟩
    obtain ⟨z,ze⟩ := C.s.allZ _ sq
    have id := (lz C z).trans ze
    refine .inr ⟨aux z,useOf C (.inr (id ▸ sq)) (id ▸ mem_positions.mp sp),fun h => omissionAbsent om (id ▸ usedHit C h),?_⟩
    have high : ¬(aux z).val<3 := by change ¬3+z.val<3; omega
    simpa only [if_neg high,omitted,id,if_pos sq] using om
  · obtain ⟨u,um,us⟩ := Finset.mem_image.mp ownSide
    let i := C.w.symm ⟨u,C.covers _ (I.point p) _ um (us ▸ mem_positions.mp sp)⟩
    have w : (C.w i).val=u := congrArg Subtype.val (C.w.apply_symm_apply _)
    have id := (lu C i).trans ((congrArg f w).trans us)
    refine .inr ⟨own i,useOf C (.inl i.isLt) (id ▸ mem_positions.mp sp),fun h => omissionAbsent om (id ▸ usedHit C h),?_⟩
    rw [if_pos (show (own i).val<3 from i.isLt),lw,w]
    have uc := (coreMem.mp (Finset.mem_sdiff.mp um).1).1
    exact omissionPencil (by simpa only [Bool.not_not] using uc : color u=(!(!c))) (us ▸ (ho u).1) om
theorem localize (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (b : (core K.A K.B (!c)).card=8) (p : P) (hp : p.val<6) :
    ∃i : A,I.p p∈used C i ∧ ∀q : P,q≠p → I.p q∈used C i → I.p q∈near (vertex I (mate p)) := by
  have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.mt ⟨p.val,hp⟩)).1
  have mh : I.m ⟨p.val,hp⟩∈vertices K.A K.B (f (I.p p)) := I.partner ⟨p.val,hp⟩ ▸ (ho _).1
  obtain ⟨s,sm,ps,loc⟩ := frameLocalized K ho pref C.fr (by omega) (I.point p) mc mh
  obtain ⟨i,eq,en⟩ := codeIndex (C:=C) (I.point p) ps sm
  exact ⟨i,useOf C en (eq ▸ ps),fun q qp qh => lm I p hp ▸ loc _ (I.point q) (I.injP.ne qp) (eq ▸ usedHit C qh)⟩
end Cached8101.TrimSix
#print axioms Cached8101.TrimSix.deletion
