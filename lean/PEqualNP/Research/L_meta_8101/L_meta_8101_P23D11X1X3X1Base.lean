import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1Base
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
abbrev l:Params:=⟨9,11,8,2,0,0,1,3,4,1,⟨11,1,3,1⟩⟩
abbrev r:Params:=⟨11,9,8,3,0,0,1,4,3,2,⟨11,3,1,1⟩⟩
abbrev fringeFeeFn (a:Atom):Int:=a.fringeFee
abbrev tagFeeFn (a:Atom):Int:=a.tagFee
abbrev primaryFringeFn (a:Atom):Int:=a.primaryFringe
abbrev primaryTagFn (a:Atom):Int:=a.primaryTag
abbrev mixedUseFn (a:Atom):Int:=a.mixedUse
abbrev mixedFringeFn (a:Atom):Int:=a.mixedFringe
def probe0 (a:Atom):Int:=if a.role=1 ∧ 2≤a.n then 1 else 0
def probe1 (a:Atom):Int:=if a.role=1 ∧ 5≤a.h then 1 else 0
def probe2 (a:Atom):Int:=if a.role=0 ∧ 1≤a.t then 1 else 0
def probe3 (a:Atom):Int:=if a.role=0 ∧ 1≤a.n then 1 else 0
def probe4 (a:Atom):Int:=if a.role=1 ∧ 1≤a.v then 1 else 0
def probe5 (a:Atom):Int:=if a.role=0 ∧ 3≤a.b then 1 else 0
def probe6 (a:Atom):Int:=if a.role=0 ∧ 2≤a.t then 1 else 0
def probe7 (a:Atom):Int:=if a.role=0 ∧ 3≤a.n then 1 else 0
def probe8 (a:Atom):Int:=if a.role=1 ∧ 4≤a.h then 1 else 0
def probe9 (a:Atom):Int:=if a.role=0 ∧ 3≤a.h then 1 else 0
def probe10 (a:Atom):Int:=if a.role=1 ∧ 2≤a.h then 1 else 0
def probe11 (a:Atom):Int:=if a.role=0 ∧ 5≤a.h then 1 else 0
def probe12 (a:Atom):Int:=if a.role=1 ∧ 4≤a.h then 1 else 0
def probe13 (a:Atom):Int:=if a.role=0 ∧ 6≤a.mt then 1 else 0
def probe14 (a:Atom):Int:=if a.role=1 ∧ 2≤a.mt then 1 else 0
def probe15 (a:Atom):Int:=if a.role=1 ∧ 5≤a.h then 1 else 0
def probe16 (a:Atom):Int:=if a.role=0 ∧ 2≤a.b then 1 else 0
def probe17 (a:Atom):Int:=if a.role=0 ∧ 2≤a.n then 1 else 0
def probe18 (a:Atom):Int:=if 3≤a.h then 1 else 0
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1Base
