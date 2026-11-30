import PEqualNP.Research.L_meta_8101.L_meta_8101_P11CoreGrid
namespace Cached8101.Cross.Density
set_option maxHeartbeats 900000
set_option maxRecDepth 10000
theorem sizeAtFloor {a b:Nat} (al:9≤a) (bl:9≤b) (au:a≤21) (bu:b≤21)
    (cap:coreFloor a b≤15) (sq: a=10 → b=10 → False):
    (a=9 ∧ b≤11) ∨ (b=9 ∧ a≤11):=by
  have grid:∀i j:Fin 13,coreFloor (9+i.val) (9+j.val)≤15 →
      (i.val=0 ∧ j.val≤2) ∨ (j.val=0 ∧ i.val≤2) ∨ (i.val=1 ∧ j.val=1):=by decide +kernel
  have g:=grid ⟨a-9,by omega⟩ ⟨b-9,by omega⟩
  change coreFloor (9+(a-9)) (9+(b-9))≤15 →
      (a-9=0 ∧ b-9≤2) ∨ (b-9=0 ∧ a-9≤2) ∨ (a-9=1 ∧ b-9=1) at g
  rw [show 9+(a-9)=a by omega,show 9+(b-9)=b by omega] at g
  rcases g cap with i|j|k
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩
  · exact (sq (by omega) (by omega)).elim
end Cached8101.Cross.Density
#print axioms Cached8101.Cross.Density.sizeAtFloor
