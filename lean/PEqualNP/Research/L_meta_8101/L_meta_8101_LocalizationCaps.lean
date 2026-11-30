import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenClientCap
namespace Cached8101

noncomputable def receivers (S : Finset V) : Finset V := by
  classical
  exact S.filter fun p => ∃ y : V, S.erase p ⊆ near y

noncomputable def targets (S E : Finset V) : Finset V := by
  classical
  exact E.filter fun y => ∃ p ∈ S, S.erase p ⊆ near y

def receiverCap (d : ℕ) := if 6 ≤ d then 0 else if d = 5 then 1 else d
def targetCap (d : ℕ) := if 6 ≤ d then 0 else if 4 ≤ d then 1 else if d = 3 then 3 else 8

theorem twoLocalizationsAgree {S : Finset V} {p r y z : V} (four : 4 ≤ S.card)
    (first : S.erase p ⊆ near y) (second : S.erase r ⊆ near z) : y = z := by
  by_contra ne
  have inc : (S.erase p).erase r ⊆ near y ∩ near z := by
    intro q hq
    obtain ⟨qr,qp⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_inter.mpr ⟨first qp,second (Finset.mem_erase.mpr ⟨qr,(Finset.mem_erase.mp qp).2⟩)⟩
  have b := (Finset.card_le_card inc).trans (commonSmall y z ne)
  rw [Finset.card_erase_eq_ite,Finset.card_erase_eq_ite] at b
  split at b <;> split at b <;> omega

theorem localizationSize {S : Finset V} (cap : ∀ z, (near z ∩ S).card ≤ 4)
    {p y} (hit : S.erase p ⊆ near y) : S.card ≤ 5 := by
  have sub : S.erase p ⊆ near y ∩ S := fun q hq => Finset.mem_inter.mpr ⟨hit hq,(Finset.mem_erase.mp hq).2⟩
  have b := (Finset.card_le_card sub).trans (cap y)
  rw [Finset.card_erase_eq_ite] at b
  split at b <;> omega

theorem receiverLimit (S : Finset V) (cap : ∀ z, (near z ∩ S).card ≤ 4) :
    (receivers S).card ≤ receiverCap S.card := by
  classical
  unfold receiverCap
  split
  next six =>
    have empty : receivers S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨y,hit⟩ := (Finset.mem_filter.mp hp).2
      have b := localizationSize cap hit
      omega
    simp [empty]
  split
  next five =>
    apply Finset.card_le_one.mpr
    intro p hp r hr
    by_contra ne
    obtain ⟨y,fst⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨z,snd⟩ := (Finset.mem_filter.mp hr).2
    have eq := twoLocalizationsAgree (by omega : 4 ≤ S.card) fst snd
    have sub : S ⊆ near y ∩ S := by
      intro q hq
      refine Finset.mem_inter.mpr ⟨?_,hq⟩
      by_cases qp : q = p
      · exact eq ▸ snd (Finset.mem_erase.mpr ⟨qp ▸ ne,hq⟩)
      · exact fst (Finset.mem_erase.mpr ⟨qp,hq⟩)
    have b := (Finset.card_le_card sub).trans (cap y)
    omega
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem targetLimit (S E : Finset V) (cap : ∀ z, (near z ∩ S).card ≤ 4) (eight : E.card = 8) :
    (targets S E).card ≤ targetCap S.card := by
  classical
  unfold targetCap
  split
  next six =>
    have empty : targets S E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨p,_,hit⟩ := (Finset.mem_filter.mp hy).2
      have b := localizationSize cap hit
      omega
    simp [empty]
  split
  next four =>
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨p,_,fst⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨r,_,snd⟩ := (Finset.mem_filter.mp hz).2
    exact twoLocalizationsAgree four fst snd
  split
  next three =>
    let T := targets S E
    have witness (y : T) : ∃ p ∈ S, S.erase p ⊆ near y.val := (Finset.mem_filter.mp y.property).2
    let g (y : T) : S := ⟨(witness y).choose,(witness y).choose_spec.1⟩
    have loc (y : T) : S.erase (g y).val ⊆ near y.val := (witness y).choose_spec.2
    have inj : Function.Injective g := by
      intro y z eq
      by_contra ne
      have nz : y.val ≠ z.val := fun h => ne (Subtype.ext h)
      have sub : S.erase (g y).val ⊆ near y.val ∩ near z.val := by
        intro q hq
        exact Finset.mem_inter.mpr ⟨loc y hq,loc z (eq ▸ hq)⟩
      have b := (Finset.card_le_card sub).trans (commonSmall y.val z.val nz)
      have e := Finset.card_erase_add_one (g y).property
      omega
    have b : T.card ≤ S.card := by simpa using Fintype.card_le_of_injective g inj
    change T.card ≤ 3
    omega
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq eight

end Cached8101
#print axioms Cached8101.receiverLimit
#print axioms Cached8101.targetLimit
