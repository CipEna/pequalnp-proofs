import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenTriangles
namespace Cached8101.Cross.BlockBudget
def squareRepresentatives:List Caps:=[⟨6,3,3,3⟩,⟨6,3,4,2⟩,⟨7,3,3,2⟩,⟨8,2,2,3⟩,⟨8,2,3,2⟩,⟨9,2,2,2⟩,⟨10,2,2,1⟩]
def orderedCaps (D:Caps):Caps:=if D.x≤D.y then D else D.flip
theorem squareWindowCount:
    sevenLeft.Nodup ∧ sevenLeft.length=9 ∧ squareRepresentatives.Nodup ∧ squareRepresentatives.length=7 ∧
    (sevenLeft.map orderedCaps).toFinset=squareRepresentatives.toFinset ∧
    sevenLeft.filter (fun d=>decide (TripleBand 3 d))=[⟨9,2,2,2⟩,⟨10,2,2,1⟩]:=by decide +kernel
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.squareWindowCount

