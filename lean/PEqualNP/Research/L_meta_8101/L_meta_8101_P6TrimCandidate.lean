import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TrimRoutes
namespace Cached8101.TrimSix
open RecipSix (P M A mate line Diagram)
open SixCore (core coreMem taggedInCore)
open Restricted
open PeerSix (pull pullMem pullCard)
attribute [local irreducible] core vertices near omissions secondary PeerSix.pull
set_option maxHeartbeats 1600000
theorem realize {K : Candidate} {f : V→OperandId 20} {c} {C : Codes K f c} (I : Rows C)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {S}
    (tight : Matching.TightSet K (paired f).card S) (six : (paired f).card=6)
    (a : 9 ≤ (core K.A K.B c).card) (b : (core K.A K.B (!c)).card=8) :
    Nonempty (Diagram (decide ((pureSigns K f c).card=1)) (decide (C.s.z 0∈secondary K f c C.fr.j ∧ (sector K c (C.s.z 0)).card≤1))) := by
  classical
  let adj (m : M) := pull I.p (near (vertex I m))
  let hold (i : A) := pull I.p (used C i)
  let miss (i : A) := pull I.p (omitted C i)
  let ownMiss (p : P) := pull I.p (omissions K (!c) (f (I.p p)))
  refine ⟨⟨adj,hold,miss,ownMiss,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro m
    split
    · rename_i early
      let j : Fin 6 := ⟨m.val,early⟩
      have lm : vertex I m=I.m j := by rw [vertex,dif_pos early]
      have bound := Plane21.matchedPencilThreeSix K ho pref tight (by omega) C.fr.unique (by simpa only [Bool.not_not] using I.mt j)
      apply (pullCard I.injP (B:=near (I.m j) ∩ core K.A K.B (!c)) ?_).trans bound
      intro q qm; exact Finset.mem_inter.mpr ⟨lm ▸ pullMem.mp qm,I.point q⟩
    · exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans_eq (nearFive _)
  · intro m l ne
    have sub : ((adj m ∩ adj l).image I.p)⊆near (vertex I m) ∩ near (vertex I l) := by
      intro v vm; obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp vm
      exact Finset.mem_inter.mpr ⟨pullMem.mp (Finset.mem_inter.mp qm).1,pullMem.mp (Finset.mem_inter.mp qm).2⟩
    simpa only [Finset.card_image_of_injective _ I.injP] using (Finset.card_le_card sub).trans (commonSmall _ _ ((vinj I ho).ne ne))
  · intro m e; exact specialCross I ho pref tight m (.inl e)
  · intro m e; exact specialCross I ho pref tight m (.inr e)
  · intro i late
    let z : Fin 2 := ⟨i.val-3,by have := i.isLt; omega⟩
    have eq : aux z=i := Fin.ext (by change 3+(i.val-3)=i.val; omega)
    apply (pullCard I.injP (B:=omitted C i) (fun _ h => pullMem.mp h)).trans
    split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have ix : i=3 := h.2
      exact ix ▸ boundSpecial C
    · rename_i h
      rw [←eq]
      apply boundSpare
      by_cases nz : z=0
      · apply Or.inr
        intro ht
        have i3 : i=3 := by rw [←eq,nz]; rfl
        apply h
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨ht,i3⟩
      · exact .inl nz
  · intro ht p pe
    simp only [decide_eq_true_eq] at ht
    exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans (extraCap (C:=C) ho pref a b ht
      (Finset.mem_sdiff.mpr ⟨I.point p,I.extra p pe⟩))
  · intro hs p early
    obtain ⟨j,js⟩ := Finset.card_eq_one.mp (of_decide_eq_true hs)
    have bound := Plane21.matchedPencilThreeSix K ho pref tight (by omega) js (I.tag p early)
    let X := Finset.univ.filter fun m => p∈adj m
    have sub : X.image (vertex I)⊆near (I.p p) ∩ core K.A K.B c := by
      intro y ym; obtain ⟨m,mm,rfl⟩ := Finset.mem_image.mp ym
      exact Finset.mem_inter.mpr ⟨near_mem.mpr (near_mem.mp (pullMem.mp (Finset.mem_filter.mp mm).2)).symm,coreOf I ho pref m⟩
    simpa only [Finset.card_image_of_injective _ (vinj I ho)] using (Finset.card_le_card sub).trans bound
  · intro hs
    obtain ⟨v,vm⟩ := Finset.card_pos.mp (show 0<(core K.A K.B c).card by omega)
    obtain ⟨s,sm,_,_⟩ := corePureSign K ho vm
    have pos := Finset.card_pos.mpr (show (pureSigns K f c).Nonempty from ⟨s,sm⟩)
    have no := of_decide_eq_false hs
    obtain ⟨h,m⟩ := missingGeometry (C:=C) ho six (by omega)
    constructor
    · apply Finset.eq_empty_iff_forall_notMem.mpr; intro q hit
      have wrong := pullMem.mp hit
      exact Finset.notMem_empty _ (α:=V) (h ▸ wrong)
    · apply Finset.eq_empty_iff_forall_notMem.mpr; intro q hit
      have wrong := pullMem.mp hit
      exact Finset.notMem_empty _ (α:=V) (m ▸ wrong)
  · intro p
    simpa only [hold,pullMem] using slots I ho p
  · intro p h u same yes
    let r : P := ⟨p.val+1,by omega⟩
    have eq (v i) : bit C (I.p v) i=true ↔ v∈hold i := by simp only [bit,decide_eq_true_eq,hold,pullMem]
    have ord : PeerSix.score (bit C (I.p p))≤PeerSix.score (bit C (I.p r)) := I.order (a:=⟨p.val,by omega⟩) (b:=⟨p.val+1,h⟩) (by change p.val≤p.val+1; omega)
    apply (eq p u).mp
    apply PeerSix.sortSound _ _ u ord _ ((eq r u).mpr yes)
    intro j ju
    have e := (eq p j).trans ((same j ju).trans (eq r j).symm)
    cases x : bit C (I.p p) j <;> cases y : bit C (I.p r) j <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
  · intro p q ne
    rcases deletion I ho pref p q ne with yes|⟨i,ph,qh,om⟩
    · apply Or.inl
      split at yes <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> exact pullMem.mpr yes
    · refine .inr ⟨i,pullMem.mpr ph,fun h => qh (pullMem.mp h),?_⟩
      split at om <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> exact pullMem.mpr om
  · intro p early
    obtain ⟨i,ph,loc⟩ := localize I ho pref b p early
    exact ⟨i,pullMem.mpr ph,fun q ne qh => pullMem.mpr (loc q ne (pullMem.mp qh))⟩
end Cached8101.TrimSix
#print axioms Cached8101.TrimSix.realize
