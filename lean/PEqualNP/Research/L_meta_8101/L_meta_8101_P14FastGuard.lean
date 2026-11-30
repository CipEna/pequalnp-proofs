import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Triples
namespace Cached8101.Cross.Hall
attribute [local instance 2500] Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
def fastTest (E W M X k):Decidable (Test E W M X k):=by unfold Test;infer_instance
attribute [local instance 2000] fastTest
def fastGuard (E Y rows):Decidable (Guard E Y rows):=by unfold Guard;infer_instance
end Cached8101.Cross.Hall
