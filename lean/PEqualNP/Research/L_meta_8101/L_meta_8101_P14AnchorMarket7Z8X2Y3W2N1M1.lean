import PEqualNP.Research.L_meta_8101.L_meta_8101_P14AnchorMarket7Z8X2Y3W2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14SmallGrid
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenBank9
namespace Cached8101.Cross.BlockBudget.AnchorMarket7Z8X2Y3W2N1M1
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
def stack : Grid
  | 0,0 => [⟨0,0,37⟩]
  | 0,1 => [⟨0,0,37⟩]
  | 1,0 => [⟨0,0,37⟩]
  | 1,1 => [⟨0,0,37⟩]
  | 2,0 => [⟨0,0,34⟩]
  | 2,1 => [⟨0,0,34⟩]
  | 3,0 => [⟨0,0,22⟩,⟨1,0,24⟩,⟨2,0,34⟩]
  | 3,1 => [⟨0,0,22⟩,⟨1,0,24⟩,⟨2,0,34⟩]
  | 4,0 => [⟨0,0,7⟩,⟨1,0,10⟩,⟨2,0,24⟩,⟨4,0,26⟩,⟨5,0,28⟩,⟨6,0,34⟩]
  | 4,1 => [⟨0,0,7⟩,⟨1,0,10⟩,⟨2,0,24⟩,⟨4,0,26⟩,⟨5,0,28⟩,⟨6,0,34⟩]
  | 5,0 => [⟨2,0,10⟩,⟨3,0,12⟩,⟨4,0,24⟩,⟨6,0,26⟩]
  | 5,1 => [⟨2,0,10⟩,⟨3,0,12⟩,⟨4,0,24⟩,⟨6,0,26⟩]
  | 6,0 => [⟨4,0,12⟩,⟨6,0,15⟩,⟨7,0,18⟩,⟨8,0,26⟩]
  | 6,1 => [⟨4,0,12⟩,⟨6,0,15⟩,⟨7,0,18⟩,⟨8,0,26⟩]
  | 7,0 => [⟨6,0,12⟩,⟨8,0,15⟩]
  | 7,1 => [⟨6,0,12⟩,⟨8,0,15⟩]
  | _,_=>[]
theorem dominates : Merged Deposit7A9.bound tinyGrid stack 7 3 AnchorMarket7Z8X2Y3W2.D:=by decide +kernel
theorem pairs : CheckedPairs AnchorMarket7Z8X2Y3W2.cats stack 10 7 AnchorMarket7Z8X2Y3W2.D:=by decide +kernel
end Cached8101.Cross.BlockBudget.AnchorMarket7Z8X2Y3W2N1M1
