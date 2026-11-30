import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SpillCase
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,10,6,2,0,0,0,4,5,3,⟨7,3,3,3⟩⟩
abbrev r:Params:=⟨10,9,6,2,0,0,0,5,4,4,⟨7,3,3,3⟩⟩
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
abbrev tagSpillFn (a:Atom):Int:=a.tagSpillCost
abbrev fringeDebit1 (a:Atom):Int:=a.fringeDebit 1
abbrev fringeRefund1 (a:Atom):Int:=a.fringeRefund 1
abbrev tagDebit2 (a:Atom):Int:=a.tagDebit 2
abbrev tagRefund2 (a:Atom):Int:=a.tagRefund 2
abbrev fringeDebit3 (a:Atom):Int:=a.fringeDebit 3
abbrev fringeRefund3 (a:Atom):Int:=a.fringeRefund 3
def probe0 (a:Atom):Int:=if a.role=0 ∧ 2≤a.t then 1 else 0
def probe1 (a:Atom):Int:=if a.role=0 ∧ 2≤a.t then 1 else 0
def probe2 (a:Atom):Int:=if a.role=1 ∧ 1≤a.n then 1 else 0
def probe3 (a:Atom):Int:=if a.role=1 ∧ 3≤a.n then 1 else 0
def probe4 (a:Atom):Int:=if a.role=1 ∧ 3≤a.mt then 1 else 0
def probe5 (a:Atom):Int:=if a.role=0 ∧ 2≤a.g then 1 else 0
def probe6 (a:Atom):Int:=if a.role=1 ∧ 3≤a.mf then 1 else 0
def probe7 (a:Atom):Int:=if a.role=0 ∧ 4≤a.mt then 1 else 0
def probe8 (a:Atom):Int:=if a.role=0 ∧ 1≤a.g then 1 else 0
def probe9 (a:Atom):Int:=if a.role=1 ∧ 4≤a.h then 1 else 0
def probe10 (a:Atom):Int:=if a.role=0 ∧ 4≤a.h then 1 else 0
def probe11 (a:Atom):Int:=if a.role=0 ∧ 6≤a.h then 1 else 0
def probe12 (a:Atom):Int:=if a.role=0 ∧ 5≤a.h then 1 else 0
def probe13 (a:Atom):Int:=if a.role=1 ∧ 3≤a.h then 1 else 0
def probe14 (a:Atom):Int:=if a.role=0 ∧ 2≤a.mf then 1 else 0
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3Base
