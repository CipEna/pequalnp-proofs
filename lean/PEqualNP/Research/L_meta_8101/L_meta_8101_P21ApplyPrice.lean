import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ActualPair
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21SizeTails
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ValidRows
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core coreMem)
attribute [local irreducible] core paired pureSigns actual countTypes
abbrev SignedRow:=Nat×Nat×Nat×TypeCount×Caps
noncomputable def actualRow (K:Candidate) (f:V→OperandId 20) (c:Bool):SignedRow:=
  ((paired f).card,(pureSigns K f c).card,(pureSigns K f (!c)).card,countTypes K f c,actual K f c)
def leftModel (a b d r e:Nat) (w:SignedRow):Params:=
  let (k,p,_,t,D):=w;⟨a,b,k,p,t.l,t.r,t.b,d,r,e,D⟩
def rightModel (a b d r e:Nat) (w:SignedRow):Params:=
  let (k,_,q,t,D):=w;⟨b,a,k,q,t.r,t.l,t.b,r,d,e,D.flip⟩
theorem applySignedRow {K f c S a b} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (al:(core K.A K.B c).card=a) (bl:(core K.A K.B (!c)).card=b)
    (sh:(a=9 ∧ b=10) ∨ (a=9 ∧ b=11) ∨ (a=10 ∧ b=10)) (edge:edges (core K.A K.B c) (core K.A K.B (!c))=16)
    (rows:List SignedRow)
    (no:∀w∈rows,pairCase (leftModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor a b) w)
      (rightModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor b a) w)):
    actualRow K f c∉rows:=by
  intro yes
  have ap:(core K.A K.B c)⊆sameColor c:=fun _ h=>mem_sameColor.mpr (coreMem.mp h).1
  have bp:(core K.A K.B (!c))⊆sameColor (!c):=fun _ h=>mem_sameColor.mpr (coreMem.mp h).1
  have geo:=caps ap bp al bl edge (by tauto)
  have tail:=sizeTails ap bp al bl edge sh
  apply caseSound ho pref tight geo.1 geo.2 tail.1 tail.2
  have eq:=no _ yes
  simpa only [paramsOf,actualRow,leftModel,rightModel,Bool.false_eq_true,ite_false,ite_true,Bool.not_not,al,bl,
    actualFlip K f c] using eq
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.applySignedRow
