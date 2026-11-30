import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24ThresholdCase
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,10,6,2,0,0,0,4,5,3,⟨8,2,2,4⟩⟩
abbrev r:Params:=⟨10,9,6,2,0,0,0,5,4,4,⟨8,2,2,4⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
abbrev fringeDebit2 (a:Atom):Int:=a.fringeDebit 2
abbrev fringeRefund2 (a:Atom):Int:=a.fringeRefund 2
abbrev threshold3 (a:Atom):Int:=Atom.holderCostAt 3 a
abbrev fringeDebit4 (a:Atom):Int:=a.fringeDebit 4
abbrev fringeRefund4 (a:Atom):Int:=a.fringeRefund 4
abbrev threshold2 (a:Atom):Int:=Atom.holderCostAt 2 a
def probe0 (a:Atom):Int:=if a.role=0 ∧ 2≤a.mf then 1 else 0
def probe1 (a:Atom):Int:=if a.role=1 ∧ 1≤a.n then 1 else 0
def probe2 (a:Atom):Int:=if a.role=1 ∧ 2≤a.mf then 1 else 0
def probe3 (a:Atom):Int:=if a.role=1 ∧ 3≤a.n then 1 else 0
def probe4 (a:Atom):Int:=if a.role=1 ∧ 4≤a.h then 1 else 0
def probe5 (a:Atom):Int:=if a.role=0 ∧ 3≤a.n then 1 else 0
def probe6 (a:Atom):Int:=if a.role=1 ∧ 2≤a.mf then 1 else 0
def probe7 (a:Atom):Int:=if a.role=0 ∧ 1≤a.n then 1 else 0
def probe8 (a:Atom):Int:=if a.role=0 ∧ 5≤a.h then 1 else 0
def probe9 (a:Atom):Int:=if a.role=1 ∧ 3≤a.h then 1 else 0
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4Base
