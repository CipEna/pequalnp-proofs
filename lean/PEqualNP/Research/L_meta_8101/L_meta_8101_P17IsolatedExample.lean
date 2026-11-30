import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossMoments
namespace Cached8101.Cross.IsolatedExample17
def firstPoints : Finset V := {0,1,2}
def secondPoints : Finset V := {3,10,19}
def firstLines : Finset V := {21,22,28}
def secondLines : Finset V := {24,31,36}
def fringePoints : Finset V := {6,9,12}
def fringeLines : Finset V := {33,34,35}
def tagPoints:=firstPoints∪secondPoints
def tagLines:=firstLines∪secondLines
def points:=tagPoints∪fringePoints
def lines:=tagLines∪fringeLines

/-- A concrete geometry realizing the isolated six-tag pattern, independent of operand labels. -/
theorem realization :
    points⊆sameColor true ∧ lines⊆sameColor false ∧ points.card=9 ∧ lines.card=9 ∧
    tagPoints.card=6 ∧ tagLines.card=6 ∧ edges points lines=15 ∧
    edges tagPoints tagLines=12 ∧ edges fringePoints tagLines=0 ∧ edges tagPoints fringeLines=0 ∧
    edges fringePoints fringeLines=3 ∧ edges firstPoints firstLines=6 ∧ edges secondPoints secondLines=6 ∧
    (∀v∈tagPoints,degree tagLines v=2) ∧ (∀v∈tagLines,degree tagPoints v=2) ∧
    (∀v∈fringePoints,degree fringeLines v=1) ∧ (∀v∈fringeLines,degree fringePoints v=1):=by decide +kernel
end Cached8101.Cross.IsolatedExample17
#print axioms Cached8101.Cross.IsolatedExample17.realization
