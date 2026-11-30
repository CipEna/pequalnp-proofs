import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Keys7342
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Keys7432
namespace Cached8101.Cross.BlockBudget.Owner19.Cross7342
set_option maxHeartbeats 18000000
set_option maxRecDepth 70000
def forbid (p q:Key×Nat):Bool:= !fitsBoth Rows19.D7342.D p.1 q.1 (Bank7342.lists p.2) (Bank7432.lists q.2)
def clean (p:Key×Nat):Bool:=Bank7432.numbered.all (forbid p)
theorem clear0:Bank7342.group0.all clean=true:=by decide +kernel
theorem clear1:Bank7342.group1.all clean=true:=by decide +kernel
theorem clear2:Bank7342.group2.all clean=true:=by decide +kernel
theorem clear3:Bank7342.group3.all clean=true:=by decide +kernel
theorem clear4:Bank7342.group4.all clean=true:=by decide +kernel
theorem clear5:Bank7342.group5.all clean=true:=by decide +kernel
theorem clear6:Bank7342.group6.all clean=true:=by decide +kernel
theorem clear7:Bank7342.group7.all clean=true:=by decide +kernel
theorem clear8:Bank7342.group8.all clean=true:=by decide +kernel
theorem clear9:Bank7342.group9.all clean=true:=by decide +kernel
theorem clear10:Bank7342.group10.all clean=true:=by decide +kernel
theorem clear11:Bank7342.group11.all clean=true:=by decide +kernel
theorem clear12:Bank7342.group12.all clean=true:=by decide +kernel
theorem empty:Bank7342.numbered.all clean=true:=by
  have eq:Bank7342.numbered=Bank7342.group0++Bank7342.group1++Bank7342.group2++Bank7342.group3++Bank7342.group4++Bank7342.group5++Bank7342.group6++Bank7342.group7++Bank7342.group8++Bank7342.group9++Bank7342.group10++Bank7342.group11++Bank7342.group12:=rfl
  rw [eq];simp only [List.all_append,clear0,clear1,clear2,clear3,clear4,clear5,clear6,clear7,clear8,clear9,clear10,clear11,clear12,Bool.and_self]
end Cached8101.Cross.BlockBudget.Owner19.Cross7342
