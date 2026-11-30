import PEqualNP.Research.L_meta_8101.L_meta_8101_ProtectedTagOmissions
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core paired vertices near omissions protectedTags signature residual
theorem dominantRows (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c p} (ph : p∈protectedTags f c)
    {m} (mc : color m=(!c)) (owner : f m=f p)
    {Y : Finset V} (yh : Y ⊆ protectedTags f c) (incl : ∀ q∈Y, signature K f c p ⊆ signature K f c q) :
    Y.card + (signature K f c p).card ≤ (near m ∩ Y).card + 4 := by
  classical
  have pt : p∈tagged f c := by unfold protectedTags at ph; exact (Finset.mem_sdiff.mp ph).1
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  let N := residual K f c p
  let Z := Y.erase p \ near m
  let T (s) := protectedTags f c ∩ omissions K c s
  have sub : Z ⊆ N.biUnion T := by
    intro q qm
    obtain ⟨qr,on⟩ := Finset.mem_sdiff.mp qm
    obtain ⟨qp,qy⟩ := Finset.mem_erase.mp qr
    have hh := yh qy
    have qt : q∈tagged f c := by unfold protectedTags at hh; exact (Finset.mem_sdiff.mp hh).1
    have qc := mem_sameColor.mp (Finset.mem_filter.mp qt).1
    have hit : p∈nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,qp.symm⟩)
    obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) hit
    have no : q∉vertices K.A K.B s := by intro h; have := mem_nearCover.mp (ok h); simp at this
    have edge (t) (tc : color t=(!c)) (ts : t∈vertices K.A K.B s) : t∈near q :=
      near_mem.mpr ((mem_nearCover.mp (ok ts)).resolve_left (fun e => negFlip c (tc.symm.trans (e.1.trans qc))))
    have nf : s≠f p := fun e => on (near_mem.mpr (near_mem.mp (edge m mc (e.symm ▸ owner ▸ (ho m).1))).symm)
    have np : s∉pureSigns K f c := by
      intro pure
      have ps : s∈signature K f c p := by unfold signature; exact Finset.mem_inter.mpr ⟨sp,pure⟩
      have qs := incl q qy ps
      unfold signature at qs
      exact no (mem_positions.mp (Finset.mem_inter.mp qs).1)
    have ns : s∈N := by unfold N residual; exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨nf,sp⟩,np⟩
    have om : q∈omissions K c s := by
      unfold omissions
      have ps : p∈sector K c s := Finset.mem_inter.mpr ⟨mem_positions.mp sp,mem_sameColor.mpr pc⟩
      exact Finset.mem_filter.mpr ⟨taggedInCore ho pref c qt,⟨p,ps⟩,no,
        fun t tm => edge t (mem_sameColor.mp (Finset.mem_inter.mp tm).2) (Finset.mem_inter.mp tm).1⟩
    rw [Finset.mem_biUnion]; exact ⟨s,ns,Finset.mem_inter.mpr ⟨hh,om⟩⟩
  have bound := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul N T 1 (fun s sm => protectedOmitCap K ho pref tight pt sm))
  have er := Finset.card_sdiff_add_card_inter (Y.erase p) (near m)
  have inside : (Y.erase p ∩ near m).card ≤ (near m ∩ Y).card := Finset.card_le_card (fun z zm =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp zm).2,(Finset.mem_erase.mp (Finset.mem_inter.mp zm).1).2⟩)
  have budget := (sigBudget K ho pref ph).2
  change N.card + _ ≤ 3 at budget
  change Z.card + _ = _ at er
  rw [Finset.card_erase_eq_ite] at er
  split at er <;> omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.dominantRows
