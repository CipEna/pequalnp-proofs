import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ECuts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8EGeometry
namespace Cached8101.Cross.Eight.Frame
open SixCore (core)
open Cached8101.CutEight (G N Arc Theory)
attribute [local irreducible] core near vertices
theorem theory (K : Candidate) {f : V→OperandId 20} {c}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (k : (paired f).card=8) (leftLive : (liveLabels K f c).card≤4) (rightLive : (liveLabels K f (!c)).card≤4)
    (total : edges (core K.A K.B c) (core K.A K.B (!c))≤11)
    (rows : ∀p∈core K.A K.B c,degree (core K.A K.B (!c)) p≤2)
    (cols : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤2) : Theory (possible K f c) := by
  constructor
  · rintro g ⟨J,H⟩; exact (J.room H J.ps J.ms).trans total
  · rintro g ⟨J,H⟩ i; exact (J.rowCount H J.ms i).trans (rows _ (J.ps i))
  · rintro g ⟨J,H⟩ i; exact (J.colCount H J.ps i).trans (cols _ (J.ms i))
  · rintro g ⟨J,H⟩; exact J.noSquare H
  · rintro g L R pl pr tr ⟨J,H⟩
    obtain ⟨d,dm,D⟩:=J.cutActual ho pref k leftLive rightLive L R pl pr tr
    exact ⟨d,dm,J,fun z zm => (Finset.mem_union.mp zm).elim (H z) (D z)⟩
  · rintro g h u inj fix sub ⟨J,H⟩
    exact ⟨J.rename u inj fix, fun z zm => H _ (sub (Finset.mem_image_of_mem _ zm))⟩
end Cached8101.Cross.Eight.Frame
#print axioms Cached8101.Cross.Eight.Frame.theory

