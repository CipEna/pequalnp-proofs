import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ThreeBankData
namespace Cached8101.Cross.BlockBudget.Cert17
open ThreeBank (bound)
def At (h:Nat):Prop:=∀n:Fin (min 3 h+1),∀o:Fin (min 3 (9-h)+1),
    Deposit 9 8 3 n h o → en n h≤10 → o.val≤4 → ∀j:Fin 3,∀v:Fin (8-n.val+1),∀e:Fin (10-en n h+1),∀b:Fin (4-o.val+1),
      0<bound j v e b → bound j v e b+h*o.val≤bound (j.val+1) (v.val+n.val) (e.val+en n h) (b.val+o.val)
instance (h):Decidable (At h):=by unfold At;infer_instance
end Cached8101.Cross.BlockBudget.Cert17
