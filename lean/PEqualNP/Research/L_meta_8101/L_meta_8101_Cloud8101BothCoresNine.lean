import PEqualNP.Research.L_meta_8101.L_meta_8101_P7FourCases
import PEqualNP.Research.L_meta_8101.L_meta_8101_FU72Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_FS71Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_FW71Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_FW72Conflict
namespace Cached8101
open SixCore (core)
theorem rejectFourOwners {mode : Nat} {single : Bool} (m : mode∈({0,1,2}:Finset Nat))
    (D : FullSix.Diagram mode single) : False := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · cases single
    · exact FW72Trace.impossible D
    · exact FW71Trace.impossible D
  · exact FS71Trace.impossible D
  · exact FU72Trace.impossible D

theorem coreNineFloor (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) : 9≤(core K.A K.B c).card := by
  have eight := bothCoresAtLeastEight K ho pref c
  by_contra! low
  have eq : (core K.A K.B (!(!c))).card=8 := by simp only [Bool.not_not]; omega
  obtain ⟨m,hm,⟨D⟩⟩ := FullSix.coversCases K ho pref tight eq
  exact rejectFourOwners hm D

def BothNine (K : Candidate) (f : V→OperandId 20) (S : Finset V) := EightProfile K f S ∧ ∀c,9≤(core K.A K.B c).card
theorem bothNineRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), BothNine K f S := by
  constructor
  · rintro goal ⟨K,_⟩; exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none; apply eightProfileRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1
    exact none ⟨K,f,S,g,coreNineFloor K w.1 w.2.1 w.2.2.1.tight⟩
def nineFloorCounts := (List.range 16).map fun j => countPairs fun a b =>
  tenWindow (6+j) a b && tenWindow (6+j) b a && decide (9≤a ∧ 9≤b)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nineFloorOrdered : nineFloorCounts=[145,141,143,143,130,117,100,81,64,49,36,25,16,9,4,1] := by decide
theorem nineFloorTotal : nineFloorCounts.sum=1204 := by rw [nineFloorOrdered]; rfl
end Cached8101
#print axioms Cached8101.coreNineFloor
#print axioms Cached8101.bothNineRemainder
#print axioms Cached8101.nineFloorTotal
