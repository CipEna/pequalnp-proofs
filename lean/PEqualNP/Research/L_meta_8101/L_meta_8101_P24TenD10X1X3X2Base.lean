import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SpillCase
namespace Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,10,7,2,0,0,0,4,5,3,⟨10,1,3,2⟩⟩
abbrev r:Params:=⟨10,9,7,3,0,0,0,5,4,4,⟨10,3,1,2⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
abbrev tagSpillFn (a:Atom):Int:=a.tagSpillCost
def probe0 (a:Atom):Int:=if a.role=1 ∧ 1≤a.n then 1 else 0
def probe1 (a:Atom):Int:=if a.role=1 ∧ 3≤a.h then 1 else 0
def probe2 (a:Atom):Int:=if a.role=0 ∧ 4≤a.h then 1 else 0
end Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2Base
