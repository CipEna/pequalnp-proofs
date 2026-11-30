import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FastGuard
namespace Cached8101.Cross.Hall
attribute [local instance 2800] fastTest Finset.decidableDforallFinset Finset.decidableExistsAndFinset
def cross (E:Rel) (T M:Finset I):Nat:=∑j∈M,(T.filter fun i=>E i j).card
def checkPair (E:Rel) (left right:List Entry) (u y:Nat):Prop:=
  if touches left u && touches right y then
    let T:=Finset.univ\mask u;let M:=Finset.univ\mask y
    6≤cross E T M → let I0:=T\Finset.univ.filter (fun p=>allows right y p);
                     ¬Test E (Visible E (mask y)) M ((Visible E (mask y))∩I0) I0.card
  else True
instance (E left right u y):Decidable (checkPair E left right u y):=by unfold checkPair;split <;> infer_instance

end Cached8101.Cross.Hall
