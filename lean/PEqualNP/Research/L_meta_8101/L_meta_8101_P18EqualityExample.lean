import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossMoments
namespace Cached8101.Cross.EqualityExample18
def tagPoints : Finset V := {0,1,2,3,5,6}
def tagLines : Finset V := {22,24,35,37,38,39}
def fringePoints : Finset V := {4,7,8}
def fringeLines : Finset V := {21,23,36}
def points:=tagPoints∪fringePoints
def lines:=tagLines∪fringeLines
/-- A degree-compatible geometry at the six-tag equality frontier. -/
theorem realized : points⊆sameColor true ∧ lines⊆sameColor false ∧ points.card=9 ∧ lines.card=9 ∧
  tagPoints.card=6 ∧ tagLines.card=6 ∧ edges points lines=16 ∧ edges tagPoints tagLines=6 ∧
  edges fringePoints tagLines=3 ∧ edges tagPoints fringeLines=5 ∧ edges fringePoints fringeLines=2 ∧
  (tagPoints.filter fun p=>degree tagLines p=0).card=1 ∧
  (tagPoints.filter fun p=>degree tagLines p=1).card=4 ∧
  (tagPoints.filter fun p=>degree tagLines p=2).card=1 ∧
  (tagPoints.filter fun p=>degree tagLines p=3).card=0 ∧
  (tagLines.filter fun p=>degree tagPoints p=0).card=2 ∧
  (tagLines.filter fun p=>degree tagPoints p=1).card=3 ∧
  (tagLines.filter fun p=>degree tagPoints p=2).card=0 ∧
  (tagLines.filter fun p=>degree tagPoints p=3).card=1:=by decide +kernel
end Cached8101.Cross.EqualityExample18
#print axioms Cached8101.Cross.EqualityExample18.realized
