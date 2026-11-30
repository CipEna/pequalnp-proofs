import PEqualNP.Research.L_meta_8101.L_meta_8101_BareExterior
namespace Cached8101.Restricted
open SixCore (core coreMem)
noncomputable def activePool (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  freeFor K f c ∪ unpairedCoreSigns K f c
noncomputable def widePool (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  (activePool K f c).filter fun s => 5 ≤ (sector K c s).card
attribute [local irreducible] core vertices near freeFor unusedSigns unpairedCoreSigns

/-- The opposite of a sole signed position has to cover the full
five-neighbor pencil. Its size also prevents it owning any of these
neighbors, putting it in their backup pool. -/
theorem soleComplement (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {p c} (pc : color p = c)
    (bare : p ∉ (activePool K f c).biUnion (sector K c)) :
    opp (f p) ∈ widePool K f (!c) := by
  classical
  let t := opp (f p)
  have seen : near p ⊆ sector K (!c) t := by
    intro q qp
    obtain ⟨s,sp,qs⟩ := edgesBySigns K.edges qp
    have multi := mem_positions.mp sp
    have eq : s = f p := by
      by_contra diff
      have dst := backupSignDestination K ho pref pc multi diff
      exact bare (Finset.mem_biUnion.mpr ⟨s,dst,Finset.mem_inter.mpr ⟨multi,mem_sameColor.mpr pc⟩⟩)
    have qc : color q = !c := pc ▸ boolOpposite (colorsDiffer (near_mem.mp qp))
    rw [eq] at qs
    exact Finset.mem_inter.mpr ⟨qs,mem_sameColor.mpr qc⟩
  have big : 5 ≤ (sector K (!c) t).card := (nearFive p) ▸ Finset.card_le_card seen
  obtain ⟨q,qn⟩ := Finset.card_pos.mp (show 0 < (near p).card by rw [nearFive]; decide)
  obtain ⟨hit,col⟩ := Finset.mem_inter.mp (seen qn)
  have qc := mem_sameColor.mp col
  have diff : t ≠ f q := by
    intro eq
    have one : sector K (!c) t ⊆ {q} := by
      intro y ys
      obtain ⟨h,yc⟩ := Finset.mem_inter.mp ys
      exact Finset.mem_singleton.mpr ((ho q).2 y (eq ▸ h) ((mem_sameColor.mp yc).trans qc.symm))
    have le := Finset.card_le_card one
    rw [Finset.card_singleton] at le
    omega
  exact Finset.mem_filter.mpr ⟨backupSignDestination K ho pref qc hit diff,big⟩

/-- A global constraint involving every vertex on the shore, including
vertices outside the core. It holds for any preferred owner assignment. -/
theorem oppositeExteriorBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    21 ≤ ((activePool K f c).biUnion (sector K c)).card + (widePool K f (!c)).card := by
  classical
  let U := (activePool K f c).biUnion (sector K c)
  let B := sameColor c \ U
  have sub : B.image (fun p => opp (f p)) ⊆ widePool K f (!c) := by
    intro t ht
    obtain ⟨p,pb,eq⟩ : ∃ p ∈ B, opp (f p) = t := Finset.mem_image.mp ht
    rw [← eq]
    change p ∈ sameColor c \ U at pb
    obtain ⟨pc,miss⟩ := Finset.mem_sdiff.mp pb
    exact soleComplement K ho pref (mem_sameColor.mp pc) miss
  have inj : Set.InjOn (fun p => opp (f p)) (B : Set V) := by
    intro p pp q qq eq
    change p ∈ sameColor c \ U at pp
    change q ∈ sameColor c \ U at qq
    apply sameOwnerInjective ho ((mem_sameColor.mp (Finset.mem_sdiff.mp pp).1).trans (mem_sameColor.mp (Finset.mem_sdiff.mp qq).1).symm)
    simpa only [oppositeTwice] using congrArg opp eq
  have bound : (B.image (fun p => opp (f p))).card ≤ (widePool K f (!c)).card := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at bound
  have inc : U ⊆ sameColor c := by
    intro p pu
    obtain ⟨s,_,ps⟩ := Finset.mem_biUnion.mp pu
    exact (Finset.mem_inter.mp ps).2
  have rest : B.card + U.card = 21 := (Finset.card_sdiff_add_card_eq_card inc).trans ((by decide : ∀ d, (sameColor d).card=21) c)
  change 21 ≤ U.card + _
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.oppositeExteriorBudget

