import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Keys7333
namespace Cached8101.Cross.BlockBudget.Owner19.Bank7333
set_option maxHeartbeats 15000000
set_option maxRecDepth 65000
def forbid (p q:Key×Nat):Bool:= !potential Rows19.D7333.D p.1 q.1 (lists p.2) (lists q.2)
def clean (p:Key×Nat):Bool:=numbered.all (forbid p)
theorem clear0:group0.all clean=true:=by decide +kernel
theorem clear1:group1.all clean=true:=by decide +kernel
theorem clear2:group2.all clean=true:=by decide +kernel
theorem clear3:group3.all clean=true:=by decide +kernel
theorem clear4:group4.all clean=true:=by decide +kernel
theorem clear5:group5.all clean=true:=by decide +kernel
theorem clear6:group6.all clean=true:=by decide +kernel
theorem clear7:group7.all clean=true:=by decide +kernel
theorem clear8:group8.all clean=true:=by decide +kernel
theorem clear9:group9.all clean=true:=by decide +kernel
theorem clear10:group10.all clean=true:=by decide +kernel
theorem empty:numbered.all clean=true:=by
  have eq:numbered=group0++group1++group2++group3++group4++group5++group6++group7++group8++group9++group10:=rfl
  rw [eq];simp only [List.all_append,clear0,clear1,clear2,clear3,clear4,clear5,clear6,clear7,clear8,clear9,clear10,Bool.and_self]
end Cached8101.Cross.BlockBudget.Owner19.Bank7333
