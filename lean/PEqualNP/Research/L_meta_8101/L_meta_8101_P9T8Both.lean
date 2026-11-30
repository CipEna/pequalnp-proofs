import PEqualNP.Research.L_meta_8101.L_meta_8101_P9T8A
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9T8B
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Prune
namespace Cached8101.ScoreTable.T8Both
set_option maxRecDepth 100000
set_option maxHeartbeats 35000000
def A2 : List S := [⟨8,0,1,0,0⟩,⟨8,1,0,0,0⟩,⟨8,1,1,0,1⟩,⟨8,2,0,2,0⟩,⟨8,2,1,2,2⟩,⟨8,3,0,6,0⟩,⟨8,4,0,12,0⟩]
theorem eqA2 : ((T8A.table.get 2).filter (fun v => v.t==8))=A2 := by rfl
def A3 : List S := [⟨8,0,2,0,0⟩,⟨8,0,3,0,8⟩,⟨8,1,1,0,0⟩,⟨8,1,2,0,1⟩,⟨8,1,3,1,8⟩,⟨8,2,0,0,0⟩,⟨8,2,1,0,1⟩,⟨8,2,1,2,0⟩,⟨8,2,2,0,2⟩,⟨8,2,3,2,8⟩,⟨8,3,0,2,0⟩,⟨8,3,1,2,1⟩,⟨8,3,1,6,0⟩,⟨8,3,2,2,3⟩,⟨8,3,3,4,8⟩,⟨8,4,0,4,0⟩,⟨8,4,1,4,2⟩,⟨8,4,1,6,1⟩,⟨8,4,1,12,0⟩,⟨8,4,2,4,4⟩,⟨8,5,0,7,0⟩,⟨8,5,1,7,2⟩,⟨8,5,1,9,1⟩,⟨8,5,2,7,4⟩,⟨8,6,0,10,0⟩,⟨8,6,1,10,2⟩,⟨8,6,1,12,1⟩,⟨8,7,0,12,0⟩]
theorem eqA3 : ((T8A.table.get 3).filter (fun v => v.t==8))=A3 := by rfl
def A4 : List S := [⟨8,0,3,0,0⟩,⟨8,1,2,0,0⟩,⟨8,1,3,0,1⟩,⟨8,2,1,0,0⟩,⟨8,2,2,0,1⟩,⟨8,2,2,2,0⟩,⟨8,2,3,0,2⟩,⟨8,2,4,0,8⟩,⟨8,3,0,0,0⟩,⟨8,3,1,0,1⟩,⟨8,3,1,2,0⟩,⟨8,3,2,0,2⟩,⟨8,3,2,2,1⟩,⟨8,3,2,6,0⟩,⟨8,3,3,0,3⟩,⟨8,3,4,2,8⟩,⟨8,4,0,2,0⟩,⟨8,4,1,2,1⟩,⟨8,4,1,4,0⟩,⟨8,4,2,2,2⟩,⟨8,4,2,6,1⟩,⟨8,4,2,12,0⟩,⟨8,4,3,2,4⟩,⟨8,4,4,3,8⟩,⟨8,5,0,4,0⟩,⟨8,5,1,4,1⟩,⟨8,5,1,7,0⟩,⟨8,5,2,4,3⟩,⟨8,5,2,5,2⟩,⟨8,5,2,9,1⟩,⟨8,5,3,4,5⟩,⟨8,5,3,5,4⟩,⟨8,5,4,4,8⟩,⟨8,6,0,6,0⟩,⟨8,6,1,6,1⟩,⟨8,6,1,10,0⟩,⟨8,6,2,6,3⟩,⟨8,6,2,8,2⟩,⟨8,6,2,12,1⟩,⟨8,6,3,6,5⟩,⟨8,6,3,8,4⟩,⟨8,7,0,7,0⟩,⟨8,7,1,7,2⟩,⟨8,7,1,8,1⟩,⟨8,7,1,12,0⟩,⟨8,7,2,7,4⟩,⟨8,7,2,8,3⟩,⟨8,7,2,10,2⟩,⟨8,7,3,7,6⟩,⟨8,7,3,8,5⟩,⟨8,8,0,8,0⟩,⟨8,8,1,8,2⟩,⟨8,8,1,10,1⟩,⟨8,8,2,8,4⟩,⟨8,8,2,10,3⟩]
theorem eqA4 : ((T8A.table.get 4).filter (fun v => v.t==8))=A4 := by rfl
def B2 : List S := [⟨8,0,2,0,0⟩,⟨8,1,0,0,0⟩,⟨8,1,1,0,1⟩,⟨8,1,2,0,2⟩,⟨8,2,0,2,0⟩,⟨8,2,1,2,2⟩,⟨8,2,2,2,4⟩,⟨8,3,0,6,0⟩]
theorem eqB2 : ((T8B.table.get 2).filter (fun v => v.t==8))=B2 := by rfl
def B3 : List S := [⟨8,0,4,0,0⟩,⟨8,1,2,0,0⟩,⟨8,1,3,0,1⟩,⟨8,1,4,0,2⟩,⟨8,2,0,0,0⟩,⟨8,2,1,0,1⟩,⟨8,2,2,0,2⟩,⟨8,2,2,2,0⟩,⟨8,2,3,0,3⟩,⟨8,2,3,2,2⟩,⟨8,2,4,0,4⟩,⟨8,3,0,2,0⟩,⟨8,3,1,2,1⟩,⟨8,3,2,2,2⟩,⟨8,3,2,6,0⟩,⟨8,3,3,2,4⟩,⟨8,3,4,2,6⟩,⟨8,4,0,4,0⟩,⟨8,4,1,4,2⟩,⟨8,4,1,6,1⟩,⟨8,4,2,4,4⟩,⟨8,4,2,6,2⟩,⟨8,4,3,4,6⟩,⟨8,4,4,4,8⟩,⟨8,5,0,8,0⟩,⟨8,5,1,8,2⟩,⟨8,5,2,8,4⟩,⟨8,6,0,10,0⟩,⟨8,6,1,10,2⟩,⟨8,7,0,12,0⟩]
theorem eqB3 : ((T8B.table.get 3).filter (fun v => v.t==8))=B3 := by rfl
def B4 : List S := [⟨8,0,6,0,0⟩,⟨8,1,4,0,0⟩,⟨8,1,5,0,1⟩,⟨8,1,6,0,2⟩,⟨8,2,2,0,0⟩,⟨8,2,3,0,1⟩,⟨8,2,4,0,2⟩,⟨8,2,4,2,0⟩,⟨8,2,5,0,3⟩,⟨8,2,5,2,2⟩,⟨8,2,6,0,4⟩,⟨8,3,0,0,0⟩,⟨8,3,1,0,1⟩,⟨8,3,2,0,2⟩,⟨8,3,2,2,0⟩,⟨8,3,3,0,3⟩,⟨8,3,3,2,1⟩,⟨8,3,4,0,4⟩,⟨8,3,4,2,2⟩,⟨8,3,4,6,0⟩,⟨8,3,5,0,5⟩,⟨8,3,5,2,4⟩,⟨8,3,6,0,6⟩,⟨8,4,0,2,0⟩,⟨8,4,1,2,1⟩,⟨8,4,2,2,2⟩,⟨8,4,2,4,0⟩,⟨8,4,3,2,3⟩,⟨8,4,3,4,2⟩,⟨8,4,3,6,1⟩,⟨8,4,4,2,4⟩,⟨8,4,4,6,2⟩,⟨8,4,5,2,6⟩,⟨8,4,6,2,8⟩,⟨8,5,0,4,0⟩,⟨8,5,1,4,1⟩,⟨8,5,2,4,2⟩,⟨8,5,2,8,0⟩,⟨8,5,3,4,4⟩,⟨8,5,3,6,3⟩,⟨8,5,3,8,2⟩,⟨8,5,4,4,6⟩,⟨8,5,4,6,4⟩,⟨8,5,5,4,8⟩,⟨8,6,0,6,0⟩,⟨8,6,1,6,1⟩,⟨8,6,2,6,2⟩,⟨8,6,2,10,0⟩,⟨8,6,3,6,4⟩,⟨8,6,3,8,3⟩,⟨8,6,3,10,2⟩,⟨8,6,4,6,6⟩,⟨8,6,4,8,4⟩,⟨8,7,0,7,0⟩,⟨8,7,1,7,2⟩,⟨8,7,1,8,1⟩,⟨8,7,2,7,4⟩,⟨8,7,2,8,2⟩,⟨8,7,2,12,0⟩,⟨8,7,3,7,6⟩,⟨8,7,3,8,4⟩,⟨8,7,3,10,3⟩,⟨8,8,0,8,0⟩,⟨8,8,1,8,2⟩,⟨8,8,1,10,1⟩,⟨8,8,2,8,4⟩,⟨8,8,2,10,2⟩]
theorem eqB4 : ((T8B.table.get 4).filter (fun v => v.t==8))=B4 := by rfl
theorem j11 : joint 8 1 1 A3 B3=true := by decide
theorem c11 : joint 8 1 1 (T8A.table.get (colors 8 1)) (T8B.table.get (colors 8 1))=true := by
  apply prune; change joint 8 1 1 ((T8A.table.get 3).filter _) ((T8B.table.get 3).filter _)=true
  rw [eqA3,eqB3]; exact j11
theorem j12 : joint 8 1 2 A4 B3=true := by decide
theorem c12 : joint 8 1 2 (T8A.table.get (colors 8 2)) (T8B.table.get (colors 8 1))=true := by
  apply prune; change joint 8 1 2 ((T8A.table.get 4).filter _) ((T8B.table.get 3).filter _)=true
  rw [eqA4,eqB3]; exact j12
theorem j13 : joint 8 1 3 A3 B3=true := by decide
theorem c13 : joint 8 1 3 (T8A.table.get (colors 8 3)) (T8B.table.get (colors 8 1))=true := by
  apply prune; change joint 8 1 3 ((T8A.table.get 3).filter _) ((T8B.table.get 3).filter _)=true
  rw [eqA3,eqB3]; exact j13
theorem j14 : joint 8 1 4 A2 B3=true := by decide
theorem c14 : joint 8 1 4 (T8A.table.get (colors 8 4)) (T8B.table.get (colors 8 1))=true := by
  apply prune; change joint 8 1 4 ((T8A.table.get 2).filter _) ((T8B.table.get 3).filter _)=true
  rw [eqA2,eqB3]; exact j14
theorem j15 : joint 8 1 5 A2 B3=true := by decide
theorem c15 : joint 8 1 5 (T8A.table.get (colors 8 5)) (T8B.table.get (colors 8 1))=true := by
  apply prune; change joint 8 1 5 ((T8A.table.get 2).filter _) ((T8B.table.get 3).filter _)=true
  rw [eqA2,eqB3]; exact j15
theorem j21 : joint 8 2 1 A3 B4=true := by decide
theorem c21 : joint 8 2 1 (T8A.table.get (colors 8 1)) (T8B.table.get (colors 8 2))=true := by
  apply prune; change joint 8 2 1 ((T8A.table.get 3).filter _) ((T8B.table.get 4).filter _)=true
  rw [eqA3,eqB4]; exact j21
theorem j22 : joint 8 2 2 A4 B4=true := by decide
theorem c22 : joint 8 2 2 (T8A.table.get (colors 8 2)) (T8B.table.get (colors 8 2))=true := by
  apply prune; change joint 8 2 2 ((T8A.table.get 4).filter _) ((T8B.table.get 4).filter _)=true
  rw [eqA4,eqB4]; exact j22
theorem j23 : joint 8 2 3 A3 B4=true := by decide
theorem c23 : joint 8 2 3 (T8A.table.get (colors 8 3)) (T8B.table.get (colors 8 2))=true := by
  apply prune; change joint 8 2 3 ((T8A.table.get 3).filter _) ((T8B.table.get 4).filter _)=true
  rw [eqA3,eqB4]; exact j23
theorem j24 : joint 8 2 4 A2 B4=true := by decide
theorem c24 : joint 8 2 4 (T8A.table.get (colors 8 4)) (T8B.table.get (colors 8 2))=true := by
  apply prune; change joint 8 2 4 ((T8A.table.get 2).filter _) ((T8B.table.get 4).filter _)=true
  rw [eqA2,eqB4]; exact j24
theorem j31 : joint 8 3 1 A3 B3=true := by decide
theorem c31 : joint 8 3 1 (T8A.table.get (colors 8 1)) (T8B.table.get (colors 8 3))=true := by
  apply prune; change joint 8 3 1 ((T8A.table.get 3).filter _) ((T8B.table.get 3).filter _)=true
  rw [eqA3,eqB3]; exact j31
theorem j32 : joint 8 3 2 A4 B3=true := by decide
theorem c32 : joint 8 3 2 (T8A.table.get (colors 8 2)) (T8B.table.get (colors 8 3))=true := by
  apply prune; change joint 8 3 2 ((T8A.table.get 4).filter _) ((T8B.table.get 3).filter _)=true
  rw [eqA4,eqB3]; exact j32
theorem j33 : joint 8 3 3 A3 B3=true := by decide
theorem c33 : joint 8 3 3 (T8A.table.get (colors 8 3)) (T8B.table.get (colors 8 3))=true := by
  apply prune; change joint 8 3 3 ((T8A.table.get 3).filter _) ((T8B.table.get 3).filter _)=true
  rw [eqA3,eqB3]; exact j33
theorem j41 : joint 8 4 1 A3 B2=true := by decide
theorem c41 : joint 8 4 1 (T8A.table.get (colors 8 1)) (T8B.table.get (colors 8 4))=true := by
  apply prune; change joint 8 4 1 ((T8A.table.get 3).filter _) ((T8B.table.get 2).filter _)=true
  rw [eqA3,eqB2]; exact j41
theorem j42 : joint 8 4 2 A4 B2=true := by decide
theorem c42 : joint 8 4 2 (T8A.table.get (colors 8 2)) (T8B.table.get (colors 8 4))=true := by
  apply prune; change joint 8 4 2 ((T8A.table.get 4).filter _) ((T8B.table.get 2).filter _)=true
  rw [eqA4,eqB2]; exact j42
theorem j51 : joint 8 5 1 A3 B2=true := by decide
theorem c51 : joint 8 5 1 (T8A.table.get (colors 8 1)) (T8B.table.get (colors 8 5))=true := by
  apply prune; change joint 8 5 1 ((T8A.table.get 3).filter _) ((T8B.table.get 2).filter _)=true
  rw [eqA3,eqB2]; exact j51
theorem checked (p q : Nat) (hp : 0<p) (hq : 0<q) (sum : p+q≤6) : joint 8 p q (T8A.table.get (colors 8 q)) (T8B.table.get (colors 8 p))=true := by
  rcases (show (p=1 ∧ q=1) ∨ (p=1 ∧ q=2) ∨ (p=1 ∧ q=3) ∨ (p=1 ∧ q=4) ∨ (p=1 ∧ q=5) ∨ (p=2 ∧ q=1) ∨ (p=2 ∧ q=2) ∨ (p=2 ∧ q=3) ∨ (p=2 ∧ q=4) ∨ (p=3 ∧ q=1) ∨ (p=3 ∧ q=2) ∨ (p=3 ∧ q=3) ∨ (p=4 ∧ q=1) ∨ (p=4 ∧ q=2) ∨ (p=5 ∧ q=1) from by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c31
  · exact c32
  · exact c33
  · exact c41
  · exact c42
  · exact c51
end Cached8101.ScoreTable.T8Both
#print axioms Cached8101.ScoreTable.T8Both.checked
