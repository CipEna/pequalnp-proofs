import PEqualNP.Research.L_meta_8101.L_meta_8101_P14AnchorMarket7Z9X2Y2W2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14SmallGrid
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenBank9
namespace Cached8101.Cross.BlockBudget.AnchorMarket7Z9X2Y2W2N1M1
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
def stack : Grid
  | 0,0 => [⟨0,0,30⟩]
  | 0,1 => [⟨0,0,30⟩]
  | 1,0 => [⟨0,0,30⟩]
  | 1,1 => [⟨0,0,30⟩]
  | 2,0 => [⟨0,0,30⟩]
  | 2,1 => [⟨0,0,30⟩]
  | 3,0 => [⟨0,0,21⟩,⟨1,0,22⟩,⟨2,0,30⟩]
  | 3,1 => [⟨0,0,21⟩,⟨1,0,22⟩,⟨2,0,30⟩]
  | 4,0 => [⟨0,0,6⟩,⟨1,0,9⟩,⟨2,0,22⟩,⟨4,0,23⟩,⟨5,0,24⟩,⟨6,0,30⟩]
  | 4,1 => [⟨0,0,6⟩,⟨1,0,9⟩,⟨2,0,22⟩,⟨4,0,23⟩,⟨5,0,24⟩,⟨6,0,30⟩]
  | 5,0 => [⟨2,0,9⟩,⟨3,0,10⟩,⟨4,0,22⟩,⟨6,0,23⟩,⟨9,0,24⟩]
  | 5,1 => [⟨2,0,9⟩,⟨3,0,10⟩,⟨4,0,22⟩,⟨6,0,23⟩,⟨9,0,24⟩]
  | 6,0 => [⟨4,0,10⟩,⟨6,0,13⟩,⟨7,0,16⟩,⟨8,0,23⟩]
  | 6,1 => [⟨4,0,10⟩,⟨6,0,13⟩,⟨7,0,16⟩,⟨8,0,23⟩]
  | 7,0 => [⟨6,0,10⟩,⟨8,0,13⟩]
  | 7,1 => [⟨6,0,10⟩,⟨8,0,13⟩]
  | _,_=>[]
theorem dominates : Merged Deposit7A9.bound tinyGrid stack 7 3 AnchorMarket7Z9X2Y2W2.D:=by decide +kernel
theorem pairs : CheckedPairs AnchorMarket7Z9X2Y2W2.cats stack 10 7 AnchorMarket7Z9X2Y2W2.D:=by decide +kernel
end Cached8101.Cross.BlockBudget.AnchorMarket7Z9X2Y2W2N1M1
