import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,11,8,2,0,0,1,3,4,1,⟨10,1,4,1⟩⟩
abbrev r:Params:=⟨11,9,8,3,0,0,1,4,3,2,⟨10,4,1,1⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
def probe0 (a:Atom):Int:=if a.role=0 ∧ 3≤a.n then 1 else 0
def probe1 (a:Atom):Int:=if a.role=1 ∧ 3≤a.h then 1 else 0
def probe2 (a:Atom):Int:=if a.role=1 ∧ 1≤a.n then 1 else 0
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1Base
