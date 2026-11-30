import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23DiscountCase
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,10,7,2,0,0,1,4,5,3,⟨9,3,2,2⟩⟩
abbrev r:Params:=⟨10,9,7,2,0,0,1,5,4,4,⟨9,2,3,2⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
abbrev fringeDebit1 (a:Atom):Int:=a.fringeDebit 1
abbrev fringeRefund1 (a:Atom):Int:=a.fringeRefund 1
abbrev fringeDebit2 (a:Atom):Int:=a.fringeDebit 2
abbrev fringeRefund2 (a:Atom):Int:=a.fringeRefund 2
abbrev fringeDebit4 (a:Atom):Int:=a.fringeDebit 4
abbrev fringeRefund4 (a:Atom):Int:=a.fringeRefund 4
def probe0 (a:Atom):Int:=if a.role=1 ∧ 4≤a.h then 1 else 0
def probe1 (a:Atom):Int:=if a.role=0 ∧ 5≤a.h then 1 else 0
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2Base
