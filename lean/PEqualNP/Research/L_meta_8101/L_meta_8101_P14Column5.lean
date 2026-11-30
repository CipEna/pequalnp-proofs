import PEqualNP.Research.L_meta_8101.L_meta_8101_P14MinColumns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Threshold
namespace Cached8101.Plane21
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance 2500] Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
theorem screen5 : ColumnCheck (pts 33535) 3 [1029137,1029140,1029144,1029200,1029264,1029392,1029648,1031184,1045520,2077712]:=by
  constructor
  · decide +kernel
  have l:lo (pts 33535) 3=({4,10,12,13,15,16,17,18,19}:Finset F):=by decide +kernel
  have z:pool (pts 33535) 3=({0,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20}:Finset F):=by decide +kernel
  rw [l,z]
  intro R rm _
  exact (by decide +kernel :∀R∈(({0,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20}:Finset F)\({4,10,12,13,15,16,17,18,19}:Finset F)).powersetCard (10-({4,10,12,13,15,16,17,18,19}:Finset F).card),∃m∈[1029137,1029140,1029144,1029200,1029264,1029392,1029648,1031184,1045520,2077712],pts m=R∪({4,10,12,13,15,16,17,18,19}:Finset F)) R rm
end Cached8101.Plane21
