import PEqualNP.Research.L_meta_8101.L_meta_8101_TwoBackupOwners
import PEqualNP.Research.L_meta_8101.L_meta_8101_UnpairedPencils
namespace Cached8101
open SixCore (core coreMem taggedInCore)

/-- Two unpaired opposite owners have neighborhoods that cover all but at
most two of the vertices without singleton operands of color c. -/
theorem nearTwoBackupPencils (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool) (room : (core K.A K.B c \ tagged f c).card < (core K.A K.B (!c)).card)
    (large : 7 ≤ (core K.A K.B (!c)).card) :
    ∃ X ⊆ core K.A K.B (!c) \ tagged f (!c), X.card ≤ 2 ∧
      (core K.A K.B c \ X.biUnion near).card ≤ 2 := by
  classical
  obtain ⟨p,hp,l,hl,m,hm,lm,inL,inM⟩ := broadOwnerExists K ho pref four c room large
  obtain ⟨X,hx,width,reaches⟩ := twoBackupOwners K ho pref four (Finset.mem_sdiff.mp hp).1
  refine ⟨X,hx,width,?_⟩
  have sub : core K.A K.B c \ X.biUnion near ⊆ insert p (near l ∩ near m) := by
    intro q hq
    obtain ⟨qd,out⟩ := Finset.mem_sdiff.mp hq
    by_cases eq : q = p
    · exact Finset.mem_insert.mpr (.inl eq)
    have both := (reaches q (Finset.mem_erase.mpr ⟨eq,qd⟩)).resolve_right out
    exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
      ⟨near_mem.mpr (both l inL (coreMem.mp hl).1).symm,
       near_mem.mpr (both m inM (coreMem.mp hm).1).symm⟩)
  have upper := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have meet := commonSmall l m lm
  omega

/-- One color with eleven singletonless vertices is impossible as soon as the
other color has at least eight. -/
theorem elevenCoreExcluded (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool) (size : (core K.A K.B c).card = 11)
    (other : 8 ≤ (core K.A K.B (!c)).card) : False := by
  classical
  have count := (taggedCount ho c).trans four
  have room := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  obtain ⟨X,hx,width,leftover⟩ := nearTwoBackupPencils K ho pref four c (by omega) (by omega)
  exact twoPencilsImpossible K ho pref four c X hx width size leftover
end Cached8101
#print axioms Cached8101.nearTwoBackupPencils
#print axioms Cached8101.elevenCoreExcluded
