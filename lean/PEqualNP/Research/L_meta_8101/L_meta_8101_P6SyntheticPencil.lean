import PEqualNP.Research.L_meta_8101.L_meta_8101_P6LowSigns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6FrameLocalization
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core vertices near omissions
/-- With at least three opposite vertices in the owner's sign, one spare
localizes at two different vertices. A single point accounts for both
the owner's omissions and every other core vertex using that spare. -/
theorem coincidentSpare (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (fr : SmallFrame K f c) (many : 7≤(core K.A K.B (!c)).card)
    {p} (pd : p∈core K.A K.B (!c)) (wide : 3≤(sector K c (f p)).card) :
    ∃s∈secondary K f c fr.j ∪ (core K.A K.B c \ tagged f c).image f,
      p∈vertices K.A K.B s ∧ ∃X : Finset V, X.card≤1 ∧ omissions K (!c) (f p)⊆X ∧
      ∀q∈core K.A K.B (!c), q≠p → q∈vertices K.A K.B s → q∈X := by
  classical
  let Y := sector K c (f p)
  let H := ((positions K.A K.B p).erase (f p)).erase fr.j
  let D := secondary K f c fr.j ∪ (core K.A K.B c \ tagged f c).image f
  have pc := (coreMem.mp pd).1
  have jfree : fr.j∈unusedSigns f := (Finset.mem_sdiff.mp fr.dest).1
  have ycolor (y : ↥Y) : color y.val=c := mem_sameColor.mp (Finset.mem_inter.mp y.property).2
  have yowned (y : ↥Y) : y.val∈vertices K.A K.B (f p) := (Finset.mem_inter.mp y.property).1
  have choice (y : ↥Y) := frameLocalized K ho pref fr many pd (ycolor y) (yowned y)
  choose s sm ps loc using choice
  have h (y : ↥Y) : s y∈H := by
    have dest : s y∈D := sm y
    have noOwner : s y≠f p := by
      rcases Finset.mem_union.mp dest with free|own
      · exact (memUnused.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp free).2).1 p).symm
      · obtain ⟨u,um,eq⟩ := Finset.mem_image.mp own
        exact eq ▸ NineLow.outsideOwner um pc
    have noPure : s y≠fr.j := by
      rcases Finset.mem_union.mp dest with free|own
      · exact (Finset.mem_erase.mp free).1
      · obtain ⟨u,_,eq⟩ := Finset.mem_image.mp own
        exact eq ▸ memUnused.mp jfree u
    exact Finset.mem_erase.mpr ⟨noPure,Finset.mem_erase.mpr ⟨noOwner,mem_positions.mpr (ps y)⟩⟩
  let g (y : ↥Y) : ↥H := ⟨s y,h y⟩
  have cap : H.card≤2 := twoSpares K (mem_positions.mpr (ho p).1) (mem_positions.mpr (fr.big pd)) (memUnused.mp jfree p)
  have cnt : Fintype.card ↥H < Fintype.card ↥Y := by simpa only [Fintype.card_coe] using (show H.card<Y.card by change 3≤Y.card at wide; omega)
  obtain ⟨i,j,ij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g cnt
  have ids : s i=s j := congrArg Subtype.val eq
  have ne : i.val≠j.val := fun e => ij (Subtype.ext e)
  refine ⟨s i,sm i,ps i,near i.val ∩ near j.val,commonSmall _ _ ne,?_,?_⟩
  · intro q qm
    exact Finset.mem_inter.mpr ⟨omissionPencil (by simpa only [Bool.not_not] using ycolor i) (yowned i) qm,
      omissionPencil (by simpa only [Bool.not_not] using ycolor j) (yowned j) qm⟩
  · intro q qm qp qs
    exact Finset.mem_inter.mpr ⟨loc i q qm qp qs,loc j q qm qp (ids ▸ qs)⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.coincidentSpare
