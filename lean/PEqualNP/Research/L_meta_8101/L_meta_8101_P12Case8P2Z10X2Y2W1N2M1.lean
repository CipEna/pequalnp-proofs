import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deposit8A9Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12G8M1Y2Double
namespace Cached8101.Cross.BlockBudget.Case8P2Z10X2Y2W1N2M1
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
def D:Caps:=⟨10,2,2,1⟩
theorem slice0 : ∀t:Fin 9,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 0 t=true:=by decide +kernel
theorem slice1 : ∀t:Fin 8,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 1 t=true:=by decide +kernel
theorem slice2 : ∀t:Fin 7,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 2 t=true:=by decide +kernel
theorem slice3 : ∀t:Fin 6,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 3 t=true:=by decide +kernel
theorem slice4 : ∀t:Fin 5,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 4 t=true:=by decide +kernel
theorem slice5 : ∀t:Fin 4,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 5 t=true:=by decide +kernel
theorem slice6 : ∀t:Fin 3,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 6 t=true:=by decide +kernel
theorem slice7 : ∀t:Fin 2,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 7 t=true:=by decide +kernel
theorem slice8 : ∀t:Fin 1,pureTest Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D 8 t=true:=by decide +kernel
theorem tested : PureTested Deposit8A9.bound G8M1Y2.two 10 8 2 2 6 D:=by
  intro t; fin_cases t
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7
  · exact slice8

end Cached8101.Cross.BlockBudget.Case8P2Z10X2Y2W1N2M1
#print axioms Cached8101.Cross.BlockBudget.Case8P2Z10X2Y2W1N2M1.tested
