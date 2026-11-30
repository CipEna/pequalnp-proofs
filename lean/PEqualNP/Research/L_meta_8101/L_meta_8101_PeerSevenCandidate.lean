import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenPeerCoordinates
namespace Cached8101.PeerSeven
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near
variable {K : Candidate} {f : V → OperandId 20} {c} {L : ElevenLoads K f c} {H : PeerPair K f c}
theorem diagramOf (I : Indices K f c L H) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : (paired f).card=7) : Nonempty Diagram := by
  classical
  let adj (i : M) := pull I.p (near (vertex I i))
  let hold (i : A) := pull I.p (vertices K.A K.B (label I i))
  let miss (i : Fin 2) := pull I.p (omissions K (!c) (I.z i))
  have countCore (u : Fin 4) : (hold (four u)).card≤(coreClients K f (!c) (I.w u).val).card := by
    apply pullCard I.injP
    intro p pm
    exact Finset.mem_filter.mpr ⟨I.point p,by simpa only [lu] using (pullMem.mp pm : I.p p∈vertices K.A K.B (label I (four u)))⟩
  have line0 : vertex I 7=H.u := (vl I (0:Fin 4)).trans I.named0
  have line1 : vertex I 8=H.v := (vl I (1:Fin 4)).trans I.named1
  have opposite (i : Fin 2) : (omissions K (!c) (I.z i)).card≤1 := by
    have out : I.z i∉pureSigns K f (!c) := fun h => I.spareNe i (Finset.mem_singleton.mp (L.frame.unique ▸ h))
    have w := L.wide _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨I.unused i,out⟩))
    exact doubleOmitCap K (by simpa only [Bool.not_not] using w)
  refine ⟨⟨adj,hold,miss,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro m hm
    have tag := I.taggedM ⟨m.val,hm⟩
    have deg := Plane21.matchedPencilThree K ho pref tight (by omega) L.frame.unique (by simpa only [Bool.not_not] using tag)
    apply le_trans (pullCard I.injP (B:=near (I.m ⟨m.val,hm⟩) ∩ core K.A K.B (!c)) ?_) deg
    intro p pm
    have eq : vertex I m=I.m ⟨m.val,hm⟩ := by simp only [vertex,dif_pos hm]
    exact Finset.mem_inter.mpr ⟨eq ▸ pullMem.mp pm,I.point p⟩
  · intro m n ne
    have sub : ((adj m ∩ adj n).image I.p) ⊆ near (vertex I m) ∩ near (vertex I n) := by
      intro v hh; obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_inter.mpr ⟨pullMem.mp (Finset.mem_inter.mp pm).1,pullMem.mp (Finset.mem_inter.mp pm).2⟩
    have b := (Finset.card_le_card sub).trans (commonSmall _ _ ((vinj I ho).ne ne))
    simpa only [Finset.card_image_of_injective _ I.injP] using b
  · intro u
    have b := countCore u
    by_cases t : u.val<2
    · rw [if_pos t]
      have uu : u=0 ∨ u=1 := by have := u.isLt; omega
      rcases uu with rfl|rfl
      · rw [I.named0] at b; exact b.trans H.sizeU
      · rw [I.named1] at b; exact b.trans H.sizeV
    · rw [if_neg t]
      apply b.trans (H.thin _ (Finset.mem_sdiff.mp (I.w u).property).1 ?_ ?_)
      · intro eq
        have h := I.w.injective (Subtype.ext (eq.trans I.named0.symm))
        exact t (h ▸ (by decide : (0 : Fin 4).val<2))
      · intro eq
        have h := I.w.injective (Subtype.ext (eq.trans I.named1.symm))
        exact t (h ▸ (by decide : (1 : Fin 4).val<2))
  · intro p pm
    have h := pullMem.mp (show p∈hold (four 0) from pm)
    rw [lu,I.named0] at h
    exact pullMem.mpr (line1 ▸ H.pencilU (Finset.mem_filter.mpr ⟨I.point p,h⟩))
  · intro p pm
    have h := pullMem.mp (show p∈hold (four 1) from pm)
    rw [lu,I.named1] at h
    exact pullMem.mpr (line0 ▸ H.pencilV (Finset.mem_filter.mpr ⟨I.point p,h⟩))
  · intro z
    exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans (opposite z)
  · intro p hp
    let N := (Finset.univ : Finset A).filter fun i => p∈hold i
    let J := ((positions K.A K.B (I.p p)).erase (f (I.p p))).erase L.frame.j
    have sub : N.image (label I) ⊆ J := by
      intro s sm
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp sm
      have h := labelNe I ho hp i
      exact Finset.mem_erase.mpr ⟨h.2,Finset.mem_erase.mpr ⟨h.1,mem_positions.mpr (pullMem.mp (Finset.mem_filter.mp im).2)⟩⟩
    have cap : J.card≤2 := twoSpares K (mem_positions.mpr (ho _).1) (mem_positions.mpr (L.frame.big (I.point p)))
      (memUnused.mp (Finset.mem_sdiff.mp L.frame.dest).1 _)
    have b := (Finset.card_le_card sub).trans cap
    simpa only [Finset.card_image_of_injective _ (linj I ho)] using b
  · intro p q hp ne
    have pc := (coreMem.mp (I.point p)).1
    obtain ⟨s,sp,om⟩ := localOmission K pc (I.point q) (I.injP.ne ne.symm)
    have sj : s≠L.frame.j := fun eq => omissionAbsent om (eq ▸ L.frame.big (I.point q))
    by_cases eq : s=f (I.p p)
    · have m := I.m ⟨p.val,hp⟩
      have mt := I.taggedM ⟨p.val,hp⟩
      have mc := mem_sameColor.mp (Finset.mem_filter.mp mt).1
      have own := I.partner ⟨p.val,hp⟩
      exact .inl (pullMem.mpr (vm I p hp ▸ omissionPencil (by simpa only [Bool.not_not] using mc) (eq ▸ own ▸ (ho _).1) om))
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) eq) with fr|ex
    · obtain ⟨z,ze⟩ := I.allZ s (Finset.mem_erase.mpr ⟨sj,fr⟩)
      exact .inr (.inr ⟨z,pullMem.mpr (lz I z ▸ ze ▸ mem_positions.mp sp),pullMem.mpr (ze ▸ om),
        fun h => omissionAbsent om (ze ▸ lz I z ▸ pullMem.mp h)⟩)
    · obtain ⟨w,wm,ws⟩ := Finset.mem_image.mp ex
      simp only [Bool.not_not] at wm
      let u := I.w.symm ⟨w,wm⟩
      have we : (I.w u).val=w := congrArg Subtype.val (I.w.apply_symm_apply _)
      have id : label I (four u)=s := (lu I u).trans ((congrArg f we).trans ws)
      have mc := (coreMem.mp (Finset.mem_sdiff.mp wm).1).1
      exact .inr (.inl ⟨u,pullMem.mpr (id ▸ mem_positions.mp sp),fun h => omissionAbsent om (id ▸ pullMem.mp h),
        pullMem.mpr ((vl I u).trans we ▸ omissionPencil (by simpa only [Bool.not_not] using mc) (ws ▸ (ho w).1) om)⟩)
end Cached8101.PeerSeven
#print axioms Cached8101.PeerSeven.diagramOf
