import PEqualNP.Research.L_meta_8101.L_meta_8101_CleanTripleRoutes
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices

theorem threeTripleDemand {ι : Type} [DecidableEq ι] (W : Finset ι) (n m : ι → Nat)
    (four : W.card = 4) (load : 9 ≤ ∑ w ∈ W, n w) (mass : 18 ≤ ∑ w ∈ W, m w)
    (cap : ∀ w ∈ W, n w ≤ 3) (active : ∀ w ∈ W, 1 ≤ n w → m w ≤ 5)
    (double : ∀ w ∈ W, 2 ≤ n w → m w ≤ 4) : 3 ≤ (W.filter fun w => 3 ≤ n w).card := by
  classical
  obtain ⟨w,ww,zero⟩ : ∃ w ∈ W, n w = 0 := by
    by_contra! none
    let U := W.filter fun w => n w ≤ 1
    have uw : U ⊆ W := Finset.filter_subset _ _
    have split := Finset.card_sdiff_add_card_eq_card uw
    have sn := Finset.sum_sdiff uw (f := n)
    have sm := Finset.sum_sdiff uw (f := m)
    have a := incidenceCap U n 1 (fun _ hu => (Finset.mem_filter.mp hu).2)
    have b := incidenceCap (W \ U) n 3 (fun w hr => cap w (Finset.mem_sdiff.mp hr).1)
    have x := incidenceCap U m 5 (fun w hu => active w (uw hu) (Nat.pos_of_ne_zero (none w (uw hu))))
    have y := incidenceCap (W \ U) m 4 (fun w hr => by
      obtain ⟨ww,out⟩ := Finset.mem_sdiff.mp hr
      apply double w ww
      by_contra! weak
      exact out (Finset.mem_filter.mpr ⟨ww,by omega⟩))
    omega
  have es := Finset.sum_erase_add W n ww
  have ex := Finset.card_erase_add_one ww
  have floor (v) (vr : v ∈ W.erase w) : 3 ≤ n v := by
    have le := individualFloor (n := n) (fun s (h : s ∈ W.erase w) => cap s (Finset.mem_erase.mp h).2)
      (show 9 ≤ ∑ s ∈ W.erase w, n s by omega) vr
    omega
  exact (show 3 = (W.erase w).card by omega).trans_le (Finset.card_le_card (show W.erase w ⊆ W.filter _ from
    fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hv).2,floor v hv⟩))

theorem cleanTripleDemand (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {D c} (clean : Clean K f c D) (nine : 9 ≤ D.card)
    (four : (extraOwners K f (!c)).card = 4)
    (routes : D ⊆ (extraOwners K f (!c)).biUnion fun w => Split.clients K f c (f w)) :
    3 ≤ ((extraOwners K f (!c)).filter fun w => 3 ≤ (Split.clients K f c (f w)).card).card := by
  classical
  let W := extraOwners K f (!c)
  let L (w : V) := Split.clients K f c (f w)
  let A (w : V) := sector K c (f w)
  let n (w) := (L w).card
  let m (w) := (A w ∩ D).card
  have load := (Finset.card_le_card routes).trans Finset.card_biUnion_le
  change D.card ≤ ∑ w ∈ W, n w at load
  have both : ∀ p ∈ D, 2 ≤ (W.filter fun w => p ∈ A w).card := by
    intro p pd
    have b := cleanNineTwoBackups K ho pref clean pd nine
    apply b.symm.le.trans (Finset.card_le_card ?_)
    intro w wb
    obtain ⟨ww,hit⟩ := Finset.mem_filter.mp wb
    exact Finset.mem_filter.mpr ⟨ww,Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr (coreMem.mp (clean.sub pd)).1⟩⟩
  have flip : (∑ p ∈ D, (W.filter fun w => p ∈ A w).card) = ∑ w ∈ W, m w := by
    have same (w) : A w ∩ D = D.filter (fun x => x ∈ A w) := by ext p; simp only [Finset.mem_inter,Finset.mem_filter]; exact and_comm
    simp only [m,same,Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  have sum := Finset.sum_le_sum both
  simp only [Finset.sum_const,smul_eq_mul] at sum
  rw [flip] at sum
  have pencil (y) : (near y ∩ D).card ≤ 4 := corePencilsAtMostFour K ho pref c clean.sub clean.rows clean.tags y
  apply threeTripleDemand W n m four (by omega) (by omega) (fun w _ => Split.clientsCapacity K ho c (f w))
  · intro w _ pos
    obtain ⟨p,pc⟩ := Finset.card_pos.mp (show 0 < (L w).card from pos)
    obtain ⟨_,y,_,_,loc⟩ := (show Split.routes K f c (f w) p from (Finset.mem_filter.mp pc).2)
    have sub : (A w ∩ D).erase p ⊆ near y ∩ D := fun q hq =>
      Finset.mem_inter.mpr ⟨loc (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1,(Finset.mem_inter.mp (Finset.mem_erase.mp hq).2).1⟩),
        (Finset.mem_inter.mp (Finset.mem_erase.mp hq).2).2⟩
    have le := (Finset.card_le_card sub).trans (pencil y)
    change (A w ∩ D).card ≤ 5
    rw [Finset.card_erase_eq_ite] at le
    split at le <;> omega
  · intro w _ two
    rcases Split.twoClientShape K f c (f w) two with tiny|⟨y,_,loc⟩
    · exact (Finset.card_le_card (Finset.inter_subset_left (s₁ := A w) (s₂ := D))).trans (tiny.trans (by decide))
    · exact (Finset.card_le_card (Finset.inter_subset_inter loc (Finset.Subset.rfl (s := D)))).trans (pencil y)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.cleanTripleDemand
