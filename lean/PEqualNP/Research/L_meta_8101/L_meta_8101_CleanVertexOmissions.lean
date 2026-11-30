import PEqualNP.Research.L_meta_8101.L_meta_8101_BalancedWitnessLoad
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices omissions freeFor
theorem oneCleanVertex (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {d p m j} (pc : color p=d) (pw : p∉(unpairedCoreSigns K f d).biUnion (sector K d)) (mc : color m=(!d)) (owner : m∈vertices K.A K.B (f p))
    (wide : core K.A K.B d ⊆ vertices K.A K.B j) {q} (qm : q∈core K.A K.B d) (ne : q≠p) :
    q∈near m ∨ q∈((freeFor K f d).erase j).biUnion (omissions K d) := by
  classical
  have qc := (coreMem.mp qm).1
  have present : p∈nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,ne.symm⟩)
  obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) present
  have sj : s≠j := by intro eq; have := mem_nearCover.mp (ok (eq ▸ wide qm)); simp at this
  have tgt (w) (cw : color w=(!d)) (wm : w∈vertices K.A K.B s) : w ∈near q :=
    near_mem.mpr ((mem_nearCover.mp (ok wm)).resolve_left (fun h => negFlip d (cw.symm.trans (h.1.trans qc))))
  by_cases eq : s=f p
  · have adj := near_mem.mp (tgt m mc (eq.symm ▸ owner))
    exact .inl (near_mem.mpr adj.symm)
  · have hit := mem_positions.mp sp
    have sec : p∈sector K d s := Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr pc⟩
    have sf := (Finset.mem_union.mp (backupSignDestination K ho pref pc hit eq)).resolve_right
      (fun sw => pw (Finset.mem_biUnion.mpr ⟨s,sw,sec⟩))
    have outside : q∉vertices K.A K.B s := by
      intro h
      have bad := mem_nearCover.mp (ok h)
      simp at bad
    have lim : sector K (!d) s ⊆ near q := fun w wm =>
      tgt w (mem_sameColor.mp (Finset.mem_inter.mp wm).2) (Finset.mem_inter.mp wm).1
    have om : q∈omissions K d s := by unfold omissions; exact Finset.mem_filter.mpr ⟨qm,⟨p,sec⟩,outside,lim⟩
    right
    rw [Finset.mem_biUnion]
    use s
    exact ⟨Finset.mem_erase.mpr ⟨sj,sf⟩,om⟩

end Cached8101.Restricted
