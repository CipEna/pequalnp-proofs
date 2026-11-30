import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23DiscountCase
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨10,10,6,2,0,0,0,4,4,2,⟨4,4,5,3⟩⟩
abbrev r:Params:=⟨10,10,6,2,0,0,0,4,4,2,⟨4,5,4,3⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
abbrev fringeDebit2 (a:Atom):Int:=a.fringeDebit 2
abbrev fringeRefund2 (a:Atom):Int:=a.fringeRefund 2
abbrev fringeDebit4 (a:Atom):Int:=a.fringeDebit 4
abbrev fringeRefund4 (a:Atom):Int:=a.fringeRefund 4
def probe0 (a:Atom):Int:=if a.role=1 ∧ 1≤a.n then 1 else 0
def probe1 (a:Atom):Int:=if a.role=1 ∧ 2≤a.mf then 1 else 0
def probe2 (a:Atom):Int:=if a.role=0 ∧ 1≤a.n then 1 else 0
def probe3 (a:Atom):Int:=if a.role=0 ∧ 5≤a.h then 1 else 0
def probe4 (a:Atom):Int:=if a.role=0 ∧ 1≤a.g then 1 else 0
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3Base
