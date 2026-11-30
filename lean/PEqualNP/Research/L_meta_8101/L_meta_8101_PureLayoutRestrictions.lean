import PEqualNP.Research.L_meta_8101.L_meta_8101_SparseOppositePencils
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem uniquePureAcrossLarge (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c}
    (big : 9 ≤ (core K.A K.B c).card) (small : (core K.A K.B (!c)).card ≤ 9) :
    (pureSigns K f (!c)).card = 1 := by
  have pos := Finset.card_pos.mpr (pureNonempty K ho pref five (!c))
  by_contra ne
  have total : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have parts := freePartition K f c
  obtain ⟨t,tp⟩ := pureNonempty K ho pref five c
  have fp := Finset.card_pos.mpr (show (freeFor K f c).Nonempty from ⟨t,pureSubsetFree tp⟩)
  obtain ⟨s,one⟩ := Finset.card_eq_one.mp (show (freeFor K f c).card = 1 by omega)
  exact noOwnedOnlyLarge K ho pref five (Split.omissions K ho pref one)
    (onlyOwnedOfSingle K ho one (by omega)) big small

theorem tenExceptionalShape (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c j h} (fr : Frame K f c j h)
    (big : 10 ≤ (core K.A K.B c).card) (small : (core K.A K.B (!c)).card ≤ 9)
    (unique : pureSigns K f c = {j}) :
    ¬ Disjoint (core K.A K.B c) (vertices K.A K.B h) ∧ (sector K (!c) h).card = 1 := by
  classical
  have broad := broadOf K ho fr (fun _ _ hp => (fr.diff (Finset.mem_singleton.mp (unique ▸ hp)).symm).elim)
  have hit : ¬ Disjoint (core K.A K.B c) (vertices K.A K.B h) := by
    intro sep
    have only : OnlyOwned K f c := by
      intro s sf
      by_contra ne
      obtain ⟨p,pc⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      obtain ⟨pd,ps,_⟩ := Finset.mem_filter.mp pc
      rcases fr.free s sf with eq|eq
      · subst s
        have sub : core K.A K.B c ⊆ sector K c j := fun q hq =>
          Finset.mem_inter.mpr ⟨broad.broad hq,mem_sameColor.mpr (coreMem.mp hq).1⟩
        have lim := (Finset.card_le_card sub).trans (activeSix K f c j (Finset.card_pos.mpr ⟨p,pc⟩))
        omega
      · exact Finset.disjoint_left.mp sep pd (eq ▸ (Finset.mem_inter.mp ps).1)
    exact noOwnedOnlyLarge K ho pref five (fullOmissionOfDisjoint K ho pref fr sep) only (by omega) small
  have atMost : (sector K (!c) h).card ≤ 1 := by
    by_contra! two
    exact hit (largeAvoidsMixed K ho pref broad five big two)
  have nonempty : (sector K (!c) h).Nonempty := by
    by_contra none
    obtain ⟨p,_,ph⟩ := Finset.not_disjoint_iff.mp hit
    have hp : h ∈ pureSigns K f c := Finset.mem_filter.mpr ⟨fr.hu,⟨p,ph⟩,by
      intro y yh
      by_contra ny
      exact none ⟨y,Finset.mem_inter.mpr ⟨yh,mem_sameColor.mpr (boolOpposite (fun e => ny (mem_sameColor.mpr e.symm)))⟩⟩⟩
    exact fr.diff (Finset.mem_singleton.mp (unique ▸ hp)).symm
  have := Finset.card_pos.mpr nonempty
  exact ⟨hit,by omega⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.uniquePureAcrossLarge
#print axioms Cached8101.Restricted.tenExceptionalShape

