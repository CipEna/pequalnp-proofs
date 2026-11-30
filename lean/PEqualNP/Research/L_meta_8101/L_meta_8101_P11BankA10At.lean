import PEqualNP.Research.L_meta_8101.L_meta_8101_P11BankA10Data
namespace Cached8101.Cross.BlockBudget.BankA10
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
def At (h : Nat) : Prop := ∀n : Fin (min 3 h+1),∀o : Fin (min 4 (10-h)+1),
    Deposit 10 7 4 n h o → en n h≤11 → o.val≤9 → ∀j : Fin 4,∀v : Fin (7-n.val+1),∀e : Fin (11-en n h+1),∀b : Fin (9-o.val+1),
      0<bound j v e b → bound j v e b+h*o.val≤bound (j.val+1) (v.val+n.val) (e.val+en n h) (b.val+o.val)
instance (h) : Decidable (At h):=by unfold At; infer_instance
end Cached8101.Cross.BlockBudget.BankA10
