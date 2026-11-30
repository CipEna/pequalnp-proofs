import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BankA10Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15SeparatedProfile
namespace Cached8101.Cross.BlockBudget.P16SevenTwelve
set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
theorem row0:Projected.clearAt TwelveA10.bound 10 7 2 1 ⟨12,1,1,1⟩ 0:=by decide +kernel
theorem row1:Projected.clearAt TwelveA10.bound 10 7 2 1 ⟨12,1,1,1⟩ 1:=by decide +kernel
theorem row2:Projected.clearAt TwelveA10.bound 10 7 2 1 ⟨12,1,1,1⟩ 2:=by decide +kernel
theorem row3:Projected.clearAt TwelveA10.bound 10 7 2 1 ⟨12,1,1,1⟩ 3:=by decide +kernel
theorem row4:Projected.clearAt TwelveA10.bound 10 7 2 1 ⟨12,1,1,1⟩ 4:=by decide +kernel
theorem row5:Projected.clearAt TwelveA10.bound 10 7 2 1 ⟨12,1,1,1⟩ 5:=by decide +kernel
theorem row6:Projected.clearAt TwelveA10.bound 10 7 2 1 ⟨12,1,1,1⟩ 6:=by decide +kernel
theorem row7:Projected.clearAt TwelveA10.bound 10 7 2 1 ⟨12,1,1,1⟩ 7:=by decide +kernel
theorem checked : ¬SmallProfile TwelveA10.bound 10 7 2 2 1 ⟨12,1,1,1⟩:=by
  apply Projected.exclude
  intro h
  fin_cases h
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
end Cached8101.Cross.BlockBudget.P16SevenTwelve
#print axioms Cached8101.Cross.BlockBudget.P16SevenTwelve.checked
