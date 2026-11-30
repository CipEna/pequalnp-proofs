import PEqualNP.Research.L_meta_8101.L_meta_8101_DisjointFourSecants
import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenCoreExclusion
namespace Cached8101
open SixCore (core coreMem taggedInCore)

/-- Two unpaired opposite neighborhoods cover at most seven core vertices. -/
theorem sevenFromBackups (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool) {X : Finset V}
    (hx : X ⊆ core K.A K.B (!c) \ tagged f (!c)) (width : X.card ≤ 2) :
    (core K.A K.B c ∩ X.biUnion near).card ≤ 7 := by
  by_contra! big
  obtain ⟨a,ax,b,bx,ab,ac,bc,sep⟩ := twoFourLines width (by omega : 8 ≤ (core K.A K.B c ∩ X.biUnion near).card)
    (fun a _ => corePencilsAtMostFour K ho pref four c a)
  exact noDisjointFourSecants K ho pref four (Finset.mem_sdiff.mp (hx ax)).2
    (Finset.mem_sdiff.mp (hx bx)).2 ab ac bc sep

/-- If there are ten core vertices on one color and eight or more on the
other, width and the four shared owners contradict the projective incidences. -/
theorem tenCoreExcluded (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c} (ten : (core K.A K.B c).card = 10)
    (other : 8 ≤ (core K.A K.B (!c)).card) : False := by
  have count := (taggedCount ho c).trans four
  have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  obtain ⟨X,hx,width,left⟩ := nearTwoBackupPencils K ho pref four c (by omega) (by omega)
  have b := sevenFromBackups K ho pref four c hx width
  have sum := Finset.card_sdiff_add_card_inter (core K.A K.B c) (X.biUnion near)
  omega

/-- Every owned operand on a nine-vertex core has its opposite clients
collinear at a different core vertex. -/
theorem nineOwnedPencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c p} (pd : p ∈ core K.A K.B c)
    (large : 9 ≤ (core K.A K.B c).card) :
    ∃ q ∈ (core K.A K.B c).erase p, ∀ y ∈ vertices K.A K.B (f p),
      color y = !c → plane.Adj q y := by
  classical
  let D := core K.A K.B c
  obtain ⟨X,hx,width,_,uses⟩ := usableBackupOwners K ho pref four pd
  let S := X.biUnion near
  have cap := sevenFromBackups K ho pref four c hx width
  change (D ∩ S).card ≤ 7 at cap
  have sum := Finset.card_sdiff_add_card_inter D S
  change 9 ≤ D.card at large
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < ((D \ S).erase p).card by
    rw [Finset.card_erase_eq_ite]; split <;> omega)
  obtain ⟨qp,h⟩ := Finset.mem_erase.mp hq
  obtain ⟨qd,out⟩ := Finset.mem_sdiff.mp h
  have erased := Finset.mem_erase.mpr ⟨qp,qd⟩
  exact ⟨q,erased,(uses q erased).resolve_right
    (fun ⟨w,wx,qw,_⟩ => out (Finset.mem_biUnion.mpr ⟨w,wx,qw⟩))⟩

end Cached8101
#print axioms Cached8101.tenCoreExcluded
#print axioms Cached8101.nineOwnedPencil
