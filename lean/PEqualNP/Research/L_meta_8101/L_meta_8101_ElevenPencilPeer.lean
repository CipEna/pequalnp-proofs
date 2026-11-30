import PEqualNP.Research.L_meta_8101.L_meta_8101_LocalOmissionDemand
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near
theorem alternateOpposite (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (L : ElevenLoads K f c) {p v s} (pt : p∈tagged f (!c))
    (avoid : p∉vertices K.A K.B (f v)) (sj : s≠L.frame.j) (sp : s∈positions K.A K.B p) :
    ∃ w∈sector K c s,w≠v := by
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  by_cases own : s=f p
  · obtain ⟨m,mc,mp,_⟩ := tagPartner ho pt
    have ms : m∈sector K c s := Finset.mem_inter.mpr ⟨own ▸ mp ▸ (ho m).1,mem_sameColor.mpr (by simpa only [Bool.not_not] using mc)⟩
    exact ⟨m,ms,fun eq => avoid ((eq ▸ mp) ▸ (ho p).1)⟩
  rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) own) with free|extra
  · have np : s∉pureSigns K f (!c) := fun h => sj (Finset.mem_singleton.mp (L.frame.unique ▸ h))
    have wide := L.wide s (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp free).1,np⟩))
    obtain ⟨w,wm,y,ym,wy⟩ := Finset.one_lt_card.mp wide
    by_cases eq : w=v
    · exact ⟨y,ym,eq ▸ wy.symm⟩
    · exact ⟨w,wm,eq⟩
  · obtain ⟨w,wm,ws⟩ := Finset.mem_image.mp extra
    have wc := (coreMem.mp (Finset.mem_sdiff.mp wm).1).1
    exact ⟨w,Finset.mem_inter.mpr ⟨ws ▸ (ho w).1,mem_sameColor.mpr (by simpa only [Bool.not_not] using wc)⟩,
      fun eq => avoid (eq ▸ ws ▸ mem_positions.mp sp)⟩

theorem widePeerBound (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (L : ElevenLoads K f c) (few : (core K.A K.B (!c) \ tagged f (!c)).card≤2)
    {u v} (uv : u≠v) {Y : Finset V} (sub : Y⊆coreClients K f (!c) u) (pencil : Y⊆near v)
    (back : coreClients K f (!c) v ⊆ near u) : Y.card≤3 := by
  classical
  by_contra! large
  let D := core K.A K.B (!c)
  let Z := Y ∩ vertices K.A K.B (f v)
  have ys : Y⊆D := fun _ h => (Finset.mem_filter.mp (sub h)).1
  have one : Z.card≤1 := (Finset.card_le_card (show Z ⊆ near u ∩ near v from fun q qm =>
    Finset.mem_inter.mpr ⟨back (Finset.mem_filter.mpr ⟨ys (Finset.mem_inter.mp qm).1,(Finset.mem_inter.mp qm).2⟩),
      pencil (Finset.mem_inter.mp qm).1⟩)).trans (commonSmall u v uv)
  let B := Z ∪ (D \ tagged f (!c))
  have smallB : B.card≤3 := (Finset.card_union_le _ _).trans (by change Z.card+(core K.A K.B (!c) \ tagged f (!c)).card≤3; omega)
  obtain ⟨p,pm,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (show B.card<Y.card by omega)
  have outside : p∉vertices K.A K.B (f v) := fun h => out (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨pm,h⟩))
  have pt : p∈tagged f (!c) := by
    by_contra h
    exact out (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ys pm,h⟩))
  let j := L.frame.j
  let T := ((positions K.A K.B p).erase (f u)).erase j
  let O (s) := Y ∩ omissions K (!c) s
  have fh := (Finset.mem_filter.mp (sub pm)).2
  have fj : f u≠j := memUnused.mp (Finset.mem_sdiff.mp L.frame.dest).1 u
  have cap : T.card≤2 := twoSpares K (mem_positions.mpr fh) (mem_positions.mpr (L.frame.big (ys pm))) fj
  have capO (s) (sm : s∈T) : (O s).card≤1 := by
    obtain ⟨sj,sm'⟩ := Finset.mem_erase.mp sm
    obtain ⟨w,wm,ne⟩ := alternateOpposite K ho pref L pt outside sj (Finset.mem_erase.mp sm').2
    have wc := mem_sameColor.mp (Finset.mem_inter.mp wm).2
    have inc : O s ⊆ near w ∩ near v := fun q qm => Finset.mem_inter.mpr
      ⟨omissionPencil (by simpa only [Bool.not_not] using wc) (Finset.mem_inter.mp wm).1 (Finset.mem_inter.mp qm).2,pencil (Finset.mem_inter.mp qm).1⟩
    exact (Finset.card_le_card inc).trans (commonSmall w v ne)
  have cov : Y.erase p ⊆ T.biUnion O := by
    intro q qm
    obtain ⟨qp,qy⟩ := Finset.mem_erase.mp qm
    obtain ⟨s,sp,om⟩ := localOmission K (coreMem.mp (ys pm)).1 (ys qy) qp
    have nj : s≠j := fun e => omissionAbsent om (e ▸ L.frame.big (ys qy))
    have nu : s≠f u := fun e => omissionAbsent om (e ▸ (Finset.mem_filter.mp (sub qy)).2)
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨nj,Finset.mem_erase.mpr ⟨nu,sp⟩⟩,Finset.mem_inter.mpr ⟨qy,om⟩⟩
  have bound := (Finset.card_le_card cov).trans (Finset.card_biUnion_le_card_mul T O 1 capO)
  have er := Finset.card_erase_add_one pm
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.widePeerBound
