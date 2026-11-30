import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TriplePrimaryData
namespace Cached8101.Cross.BlockBudget.Triple16
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem lane0:lane 0=true:=by decide +kernel
theorem lane1:lane 1=true:=by decide +kernel
theorem lane2:lane 2=true:=by decide +kernel
theorem lane3:lane 3=true:=by decide +kernel
theorem lane4:lane 4=true:=by decide +kernel
theorem lane5:lane 5=true:=by decide +kernel
theorem lane6:lane 6=true:=by decide +kernel
theorem lane7:lane 7=true:=by decide +kernel
theorem allLanes:∀h:Fin 8,lane h=true:=by
  intro h;fin_cases h
  · exact lane0
  · exact lane1
  · exact lane2
  · exact lane3
  · exact lane4
  · exact lane5
  · exact lane6
  · exact lane7
end Cached8101.Cross.BlockBudget.Triple16
