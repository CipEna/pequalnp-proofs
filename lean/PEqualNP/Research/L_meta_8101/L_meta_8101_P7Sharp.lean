import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossEquality
namespace Cached8101.Cross
def point8_10 : Finset V := {0,1,2,3,4,6,7,9}
def line8_10 : Finset V := {22,25,31,33,34,36,37,38,39,40}
theorem sharp8_10 : point8_10⊆sameColor true ∧ line8_10⊆sameColor false ∧ point8_10.card=8 ∧ line8_10.card=10 ∧ edges point8_10 line8_10=10 := by decide
def point9_9 : Finset V := {0,1,3,4,7,10,11,12,13}
def line9_9 : Finset V := {22,23,25,26,34,35,36,37,40}
theorem sharp9_9 : point9_9⊆sameColor true ∧ line9_9⊆sameColor false ∧ point9_9.card=9 ∧ line9_9.card=9 ∧ edges point9_9 line9_9=9 := by decide
def point9_10 : Finset V := {0,1,3,4,7,10,11,12,13}
def line9_10 : Finset V := {21,22,23,25,26,34,35,36,37,40}
theorem sharp9_10 : point9_10⊆sameColor true ∧ line9_10⊆sameColor false ∧ point9_10.card=9 ∧ line9_10.card=10 ∧ edges point9_10 line9_10=12 := by decide
def point10_10 : Finset V := {0,1,2,3,4,5,6,7,8,9}
def line10_10 : Finset V := {31,32,33,34,35,36,37,38,39,40}
theorem sharp10_10 : point10_10⊆sameColor true ∧ line10_10⊆sameColor false ∧ point10_10.card=10 ∧ line10_10.card=10 ∧ edges point10_10 line10_10=15 := by decide
end Cached8101.Cross
#print axioms Cached8101.Cross.sharp9_9
