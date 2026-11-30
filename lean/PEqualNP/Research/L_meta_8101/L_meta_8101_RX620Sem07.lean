import PEqualNP.Research.L_meta_8101.L_meta_8101_RX620Value
namespace Cached8101.RX620Trace
open RecipSix
set_option maxRecDepth 8000
set_option linter.unusedVariables false
theorem rules14 (D : Diagram false false) : Input14 (value D) := by
  classical
  exact {
    c2706 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 2∈D.hold 4 from h))
    c2707 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 2∈D.miss 4 from h))
    c2708 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 3∈D.hold 4 from h))
    c2709 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 3∈D.miss 4 from h))
    c2710 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 4∈D.hold 4 from h))
    c2711 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).2] using (show 4∈D.miss 4 from h))
    c2712 := fun h => (Finset.notMem_empty _ (α:=P)) (by simpa only [(D.missing rfl).1] using (show 5∈D.hold 4 from h))
  }

end Cached8101.RX620Trace
