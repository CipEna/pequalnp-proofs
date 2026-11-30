import PEqualNP.Research.L_meta_8101.L_meta_8101_NineClientCounting
namespace Cached8101
open SixCore (core coreMem taggedInCore)

theorem noNineSquare (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool) (nine : (core K.A K.B c).card = 9)
    (other : (core K.A K.B (!c)).card = 9) : False := by
  classical
  let U := extraOwners K f c
  let L := smallOwners K f (!c)
  let S := smallOwners K f c
  have fewL : L.card ≤ 1 := nineFewSmall K ho pref four other (by simpa using nine)
  have fewS : S.card ≤ 1 := nineFewSmall K ho pref four nine other
  have lu : L ⊆ U := by
    intro p hp
    exact (by simpa using (Finset.mem_filter.mp hp).1 : p ∈ extraOwners K f c)
  have five : U.card = 5 := by
    have cnt := (taggedCount ho c).trans four
    have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
    change (core K.A K.B c \ tagged f c).card = 5
    omega
  have sizes := Finset.card_sdiff_add_card_eq_card lu
  have sub : U \ L ⊆ S.biUnion (coreClients K f c) := by
    intro p hp
    obtain ⟨pu,out⟩ := Finset.mem_sdiff.mp hp
    have pd := (Finset.mem_sdiff.mp pu).1
    have many : 3 ≤ (coreClients K f (!c) p).card := by
      by_contra! sm
      apply out
      exact Finset.mem_filter.mpr ⟨by simpa using pu,by omega⟩
    obtain ⟨w,ws,pw⟩ := largeNeedsSmall K ho pref four pd (by omega) many
    exact Finset.mem_biUnion.mpr ⟨w,ws,pw⟩
  have b := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul S (coreClients K f c) 2 (fun w hw => (Finset.mem_filter.mp hw).2))
  omega

end Cached8101
#print axioms Cached8101.noNineSquare
