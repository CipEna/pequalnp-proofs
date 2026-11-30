import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut00
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut01
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut02
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut03
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut04
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut05
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut06
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut07
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut08
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut09
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut10
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut11
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut12
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut13
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut14
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut15
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut16
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCut17
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm10
namespace Cached8101.Plane21
theorem excludesTen {D : Finset F} (ten : D.card=10) : ¬Conditions D := by
  intro h
  obtain ⟨r,e,eq⟩ := N10 D ten
  have out := conditionsMap e h
  rw [eq] at out
  change Fin 18 at r
  fin_cases r
  · exact reject0 out
  · exact reject1 out
  · exact reject2 out
  · exact reject3 out
  · exact reject4 out
  · exact reject5 out
  · exact reject6 out
  · exact reject7 out
  · exact reject8 out
  · exact reject9 out
  · exact reject10 out
  · exact reject11 out
  · exact reject12 out
  · exact reject13 out
  · exact reject14 out
  · exact reject15 out
  · exact reject16 out
  · exact reject17 out
end Cached8101.Plane21
#print axioms Cached8101.Plane21.excludesTen
