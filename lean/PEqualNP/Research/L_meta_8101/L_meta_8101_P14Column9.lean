import PEqualNP.Research.L_meta_8101.L_meta_8101_P14MinColumns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Threshold
namespace Cached8101.Plane21
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance 2500] Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
theorem screen9 : ColumnCheck (pts 69887) 2 [1041936,1566224,1959440,2089488,2090000,2090496]:=by
  constructor
  · decide +kernel
  have l:lo (pts 69887) 2=({13,14,15,16,18}:Finset F):=by decide +kernel
  have z:pool (pts 69887) 2=({4,9,10,13,14,15,16,17,18,19,20}:Finset F):=by decide +kernel
  rw [l,z]
  intro R rm _
  exact (by decide +kernel :∀R∈(({4,9,10,13,14,15,16,17,18,19,20}:Finset F)\({13,14,15,16,18}:Finset F)).powersetCard (10-({13,14,15,16,18}:Finset F).card),∃m∈[1041936,1566224,1959440,2089488,2090000,2090496],pts m=R∪({13,14,15,16,18}:Finset F)) R rm
end Cached8101.Plane21
