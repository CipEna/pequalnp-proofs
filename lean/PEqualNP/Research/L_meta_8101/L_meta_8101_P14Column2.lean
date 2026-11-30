import PEqualNP.Research.L_meta_8101.L_meta_8101_P14MinColumns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Threshold
namespace Cached8101.Plane21
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance 2500] Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
theorem screen2 : ColumnCheck (pts 2559) 2 [2093568]:=by
  constructor
  · decide +kernel
  have l:lo (pts 2559) 2=({14,15,16,17,19}:Finset F):=by decide +kernel
  have z:pool (pts 2559) 2=({9,12,13,14,15,16,17,18,19,20}:Finset F):=by decide +kernel
  rw [l,z]
  intro R rm _
  exact (by decide +kernel :∀R∈(({9,12,13,14,15,16,17,18,19,20}:Finset F)\({14,15,16,17,19}:Finset F)).powersetCard (10-({14,15,16,17,19}:Finset F).card),∃m∈[2093568],pts m=R∪({14,15,16,17,19}:Finset F)) R rm
end Cached8101.Plane21
