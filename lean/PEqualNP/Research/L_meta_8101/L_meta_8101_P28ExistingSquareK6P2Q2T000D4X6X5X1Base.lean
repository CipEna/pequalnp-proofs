import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23DiscountCase
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨10,10,6,2,0,0,0,4,4,2,⟨4,6,5,1⟩⟩
abbrev r:Params:=⟨10,10,6,2,0,0,0,4,4,2,⟨4,5,6,1⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
abbrev fringeDebit1 (a:Atom):Int:=a.fringeDebit 1
abbrev fringeRefund1 (a:Atom):Int:=a.fringeRefund 1
abbrev fringeDebit4 (a:Atom):Int:=a.fringeDebit 4
abbrev fringeRefund4 (a:Atom):Int:=a.fringeRefund 4
abbrev tagDebit4 (a:Atom):Int:=a.tagDebit 4
abbrev tagRefund4 (a:Atom):Int:=a.tagRefund 4
def probe0 (a:Atom):Int:=if a.role=0 ∧ 1≤a.t then 1 else 0
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1Base
