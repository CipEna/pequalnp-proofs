import PEqualNP.Research.L_meta_8101.L_meta_8101_P16FastRows
namespace Cached8101.Cross.BlockBudget.Bare16.C1
set_option maxRecDepth 200000
set_option maxHeartbeats 3000000
def pool:Nat→List BRow
| 0=>[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,0,4⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨0,1,3⟩,⟨0,1,4⟩,⟨0,2,0⟩,⟨0,2,1⟩,⟨0,2,2⟩,⟨0,2,3⟩,⟨0,2,4⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,3,4⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,4,3⟩,⟨0,4,4⟩,⟨0,5,0⟩,⟨0,5,1⟩,⟨0,5,2⟩,⟨0,5,3⟩,⟨0,5,4⟩,⟨0,6,0⟩,⟨0,6,1⟩,⟨0,6,2⟩,⟨0,6,3⟩,⟨0,6,4⟩,⟨0,7,0⟩,⟨0,7,1⟩,⟨0,7,2⟩,⟨0,7,3⟩,⟨0,7,4⟩]
| 1=>[⟨1,0,0⟩,⟨1,0,1⟩,⟨1,0,2⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨1,1,2⟩,⟨1,1,3⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨1,2,2⟩,⟨1,3,0⟩,⟨1,3,1⟩,⟨1,4,0⟩]
| 2=>[⟨2,0,0⟩,⟨2,0,1⟩,⟨2,1,0⟩,⟨2,1,1⟩,⟨2,2,0⟩,⟨2,2,1⟩,⟨2,3,0⟩]
| 3=>[⟨3,1,0⟩,⟨3,2,0⟩,⟨3,3,0⟩]
| 4=>[]
| 5=>[]
| 6=>[]
| 7=>[]
| _=>[]
def mix (t z:Nat):Bool:=
  decide (t=0)
theorem poolEq:∀n:Fin 8,pool n=rows 7 4 ⟨7,4,2,2⟩ n:=by decide +kernel
theorem mixEq:∀t:Fin 8,∀v:Fin 8,mix t v=mz 7 ⟨7,4,2,2⟩ 0 t v:=by decide +kernel
def branch (n:Nat):Bool:=(pool n).all fun r=>if ez r≤7 ∧ xx r≤4 then fast pool mix 4 6 2 (7-r.t) (7-ez r) (4-xx r) (5-r.g) (2-r.b) (0+metric 4 r) else true
end Cached8101.Cross.BlockBudget.Bare16.C1
