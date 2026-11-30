import PEqualNP.Research.L_meta_8101.L_meta_8101_P7FourRoutes
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7FourDiagram
namespace Cached8101.FullSix
open SixCore (core coreMem taggedInCore)
open Restricted
open PeerSix (pull pullMem pullCard)
attribute [local irreducible] core vertices near omissions secondary PeerSix.pull
set_option maxHeartbeats 1600000
structure CutSpec {K : Candidate} {f : V→OperandId 20} {c} (C : Codes K f c) (mode : Nat) : Prop where
  freeCap : ∀i : Fin 2, (mode≠1 ∨ i≠0) → (omitted C (aux i)).card≤1
  align : mode=1 → omitted C (aux 0)⊆near (C.w 0).val
  slim : mode≠0 → ∀i : Fin 4,i≠0 → (coreClients K f (!c) (C.w i).val).card≤1
  extra : mode≠2 → ∀p∈core K.A K.B (!c) \ tagged f (!c), (omissions K (!c) (f p)).card≤1
  demand : mode=0 → ∀p∈core K.A K.B (!c),1≤(backupsOf K f (!c) p).card
theorem realize {K : Candidate} {f : V→OperandId 20} {c} {C : Codes K f c} (I : Rows C)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {S}
    (tight : Matching.TightSet K (paired f).card S) (six : (paired f).card=6)
    (a : 9 ≤ (core K.A K.B c).card) (b : (core K.A K.B (!c)).card=8) {mode : Nat} (spec : CutSpec C mode)
    (sort : mode=0 → ∀i j : Fin 4, j.val=i.val+1 →
      (I.p 6∈vertices K.A K.B (f (C.w j).val) → I.p 6∈vertices K.A K.B (f (C.w i).val)) ∧
      ((I.p 6∈vertices K.A K.B (f (C.w i).val) ↔ I.p 6∈vertices K.A K.B (f (C.w j).val)) →
       I.p 7∈vertices K.A K.B (f (C.w j).val) → I.p 7∈vertices K.A K.B (f (C.w i).val))) :
    Nonempty (Diagram mode (decide ((pureSigns K f c).card=1))) := by
  classical
  let adj (m : M) := pull I.p (near (vertex I m))
  let hold (i : A) := pull I.p (used C i)
  let miss (i : A) := pull I.p (omitted C i)
  let ownMiss (p : P) := pull I.p (omissions K (!c) (f (I.p p)))
  refine ⟨⟨adj,hold,miss,ownMiss,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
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
  · intro i late allow
    let z : Fin 2 := ⟨i.val-4,by have := i.isLt; omega⟩
    have eq : aux z=i := Fin.ext (by change 4+(i.val-4)=i.val; omega)
    apply (pullCard I.injP (B:=omitted C i) (fun _ h => pullMem.mp h)).trans
    rw [←eq]
    apply spec.freeCap
    rcases allow with a|b
    · exact .inl a
    · exact .inr (fun iz => b (eq.symm.trans (by rw [iz]; rfl)))
  · intro e q qm
    have h := spec.align e (pullMem.mp qm)
    exact pullMem.mpr (show I.p q∈near (vertex I 6) from h)
  · intro e i ne
    apply (pullCard I.injP (B:=coreClients K f (!c) (C.w i).val) ?_).trans (spec.slim e i ne)
    intro q qm
    exact Finset.mem_filter.mpr ⟨I.point q,lu C i ▸ usedHit C (pullMem.mp qm)⟩
  · intro e p pe
    exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans (spec.extra e _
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
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hit
    exact Finset.notMem_empty _ (α:=V) (h ▸ pullMem.mp hit)
  · intro e p
    obtain ⟨w,wm⟩ := Finset.card_pos.mp (spec.demand e _ (I.point p))
    obtain ⟨wu,wh⟩ := Finset.mem_filter.mp wm
    have inside : w∈core K.A K.B c \ tagged f c := by simpa only [extraOwners,Bool.not_not] using wu
    let i := C.w.symm ⟨w,C.covers _ (I.point p) w inside wh⟩
    have eq : (C.w i).val=w := congrArg Subtype.val (C.w.apply_symm_apply _)
    exact ⟨i,pullMem.mpr (useOf C (.inl i.isLt) (lu C i ▸ eq ▸ wh))⟩
  · intro p
    simpa only [hold,pullMem] using slots I ho p
  · intro p h u same yes
    let r : P := ⟨p.val+1,by omega⟩
    have eq (v i) : bit C (I.p v) i=true ↔ v∈hold (five i) := by simp only [bit,decide_eq_true_eq,hold,pullMem]
    have ord : PeerSix.score (bit C (I.p p))≤PeerSix.score (bit C (I.p r)) := I.order (a:=⟨p.val,by omega⟩) (b:=⟨p.val+1,h⟩) (by change p.val≤p.val+1; omega)
    apply (eq p u).mp
    apply PeerSix.sortSound _ _ u ord _ ((eq r u).mpr yes)
    intro j ju
    have e := (eq p j).trans ((same j ju).trans (eq r j).symm)
    cases x : bit C (I.p p) j <;> cases y : bit C (I.p r) j <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
  · intro z i j ij
    have equiv (p : P) (k : Fin 4) : p∈hold (own k) ↔ I.p p∈vertices K.A K.B (f (C.w k).val) :=
      ⟨fun h => lu C k ▸ usedHit C (pullMem.mp h),fun h => pullMem.mpr (useOf C (.inl k.isLt) (lu C k ▸ h))⟩
    obtain ⟨six,seven⟩ := sort z i j ij
    exact ⟨fun h => (equiv _ _).mpr (six ((equiv _ _).mp h)),fun e h =>
      (equiv _ _).mpr (seven ((equiv _ _).symm.trans (e.trans (equiv _ _))) ((equiv _ _).mp h))⟩
  · intro p q ne
    rcases deletion I ho pref p q ne with yes|⟨i,ph,qh,om⟩
    · apply Or.inl
      split at yes <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> exact pullMem.mpr yes
    · refine .inr ⟨i,pullMem.mpr ph,fun h => qh (pullMem.mp h),?_⟩
      split at om <;> rename_i h <;> simp only [h,ite_true,ite_false] <;> exact pullMem.mpr om
  · intro p early
    obtain ⟨i,ph,loc⟩ := localize I ho pref b p early
    exact ⟨i,pullMem.mpr ph,fun q ne qh => pullMem.mpr (loc q ne (pullMem.mp qh))⟩
end Cached8101.FullSix
#print axioms Cached8101.FullSix.realize
