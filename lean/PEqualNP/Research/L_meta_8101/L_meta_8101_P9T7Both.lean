import PEqualNP.Research.L_meta_8101.L_meta_8101_P9T7A
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9T7B
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Prune
namespace Cached8101.ScoreTable.T7Both
set_option maxRecDepth 100000
set_option maxHeartbeats 35000000
def A2 : List S := [⟨7,0,2,0,0⟩,⟨7,1,0,0,0⟩,⟨7,1,1,0,1⟩,⟨7,1,2,0,2⟩,⟨7,2,0,2,0⟩,⟨7,2,1,2,2⟩,⟨7,2,2,6,6⟩,⟨7,3,0,6,0⟩,⟨7,3,1,8,3⟩,⟨7,4,0,9,0⟩,⟨7,5,0,12,0⟩]
theorem eqA2 : ((T7A.table.get 2).filter (fun v => v.t==7))=A2 := by rfl
def A3 : List S := [⟨7,0,4,0,0⟩,⟨7,1,2,0,0⟩,⟨7,1,3,0,1⟩,⟨7,1,4,0,2⟩,⟨7,1,5,0,11⟩,⟨7,2,0,0,0⟩,⟨7,2,1,0,1⟩,⟨7,2,2,0,2⟩,⟨7,2,2,2,0⟩,⟨7,2,3,0,3⟩,⟨7,2,3,2,2⟩,⟨7,2,4,0,4⟩,⟨7,2,5,2,11⟩,⟨7,3,0,2,0⟩,⟨7,3,1,2,1⟩,⟨7,3,2,2,2⟩,⟨7,3,2,6,0⟩,⟨7,3,3,2,4⟩,⟨7,3,3,8,3⟩,⟨7,3,4,3,10⟩,⟨7,3,4,4,8⟩,⟨7,3,4,6,6⟩,⟨7,4,0,4,0⟩,⟨7,4,1,4,2⟩,⟨7,4,1,5,1⟩,⟨7,4,2,4,4⟩,⟨7,4,2,5,2⟩,⟨7,4,2,9,0⟩,⟨7,4,3,4,7⟩,⟨7,4,3,5,4⟩,⟨7,5,0,6,0⟩,⟨7,5,1,6,2⟩,⟨7,5,1,8,1⟩,⟨7,5,2,6,4⟩,⟨7,5,2,8,2⟩,⟨7,5,2,12,0⟩,⟨7,5,3,6,7⟩,⟨7,5,3,8,4⟩,⟨7,6,0,8,0⟩,⟨7,6,1,8,2⟩,⟨7,6,1,10,1⟩,⟨7,6,2,8,4⟩,⟨7,6,2,10,2⟩,⟨7,7,0,10,0⟩,⟨7,7,1,10,2⟩,⟨7,7,1,12,1⟩]
theorem eqA3 : ((T7A.table.get 3).filter (fun v => v.t==7))=A3 := by rfl
def A4 : List S := [⟨7,0,6,0,0⟩,⟨7,1,4,0,0⟩,⟨7,1,5,0,1⟩,⟨7,1,6,0,2⟩,⟨7,2,2,0,0⟩,⟨7,2,3,0,1⟩,⟨7,2,4,0,2⟩,⟨7,2,4,2,0⟩,⟨7,2,5,0,3⟩,⟨7,2,5,2,2⟩,⟨7,2,6,0,4⟩,⟨7,2,7,0,11⟩,⟨7,3,0,0,0⟩,⟨7,3,1,0,1⟩,⟨7,3,2,0,2⟩,⟨7,3,2,2,0⟩,⟨7,3,3,0,3⟩,⟨7,3,3,2,1⟩,⟨7,3,4,0,4⟩,⟨7,3,4,2,2⟩,⟨7,3,4,6,0⟩,⟨7,3,5,0,5⟩,⟨7,3,5,2,4⟩,⟨7,3,5,8,3⟩,⟨7,3,6,0,6⟩,⟨7,3,7,1,12⟩,⟨7,3,7,2,11⟩,⟨7,4,0,2,0⟩,⟨7,4,1,2,1⟩,⟨7,4,2,2,2⟩,⟨7,4,2,4,0⟩,⟨7,4,3,2,3⟩,⟨7,4,3,4,2⟩,⟨7,4,3,5,1⟩,⟨7,4,4,2,4⟩,⟨7,4,4,5,2⟩,⟨7,4,4,9,0⟩,⟨7,4,5,2,6⟩,⟨7,4,5,3,5⟩,⟨7,4,5,5,4⟩,⟨7,4,6,2,9⟩,⟨7,4,6,3,6⟩,⟨7,5,0,4,0⟩,⟨7,5,1,4,1⟩,⟨7,5,2,4,2⟩,⟨7,5,2,6,0⟩,⟨7,5,3,4,3⟩,⟨7,5,3,6,2⟩,⟨7,5,3,8,1⟩,⟨7,5,4,4,4⟩,⟨7,5,4,8,2⟩,⟨7,5,4,12,0⟩,⟨7,5,5,4,6⟩,⟨7,5,5,6,5⟩,⟨7,5,5,8,4⟩,⟨7,5,6,4,9⟩,⟨7,5,6,6,6⟩,⟨7,6,0,5,0⟩,⟨7,6,1,5,1⟩,⟨7,6,2,5,2⟩,⟨7,6,2,8,0⟩,⟨7,6,3,5,4⟩,⟨7,6,3,6,3⟩,⟨7,6,3,8,2⟩,⟨7,6,3,10,1⟩,⟨7,6,4,5,6⟩,⟨7,6,4,6,4⟩,⟨7,6,4,10,2⟩,⟨7,6,5,5,8⟩,⟨7,6,5,6,6⟩,⟨7,7,0,6,0⟩,⟨7,7,1,6,1⟩,⟨7,7,2,6,2⟩,⟨7,7,2,10,0⟩,⟨7,7,3,6,4⟩,⟨7,7,3,8,3⟩,⟨7,7,3,10,2⟩,⟨7,7,3,12,1⟩,⟨7,7,4,6,6⟩,⟨7,7,4,8,4⟩]
theorem eqA4 : ((T7A.table.get 4).filter (fun v => v.t==7))=A4 := by rfl
def B2 : List S := [⟨7,0,3,0,0⟩,⟨7,1,0,0,0⟩,⟨7,1,1,0,1⟩,⟨7,1,2,0,2⟩,⟨7,1,3,0,3⟩,⟨7,2,0,2,0⟩,⟨7,2,1,2,2⟩,⟨7,2,2,2,4⟩,⟨7,3,0,6,0⟩]
theorem eqB2 : ((T7B.table.get 2).filter (fun v => v.t==7))=B2 := by rfl
def B3 : List S := [⟨7,0,6,0,0⟩,⟨7,1,3,0,0⟩,⟨7,1,4,0,1⟩,⟨7,1,5,0,2⟩,⟨7,1,6,0,3⟩,⟨7,2,0,0,0⟩,⟨7,2,1,0,1⟩,⟨7,2,2,0,2⟩,⟨7,2,3,0,3⟩,⟨7,2,3,2,0⟩,⟨7,2,4,0,4⟩,⟨7,2,4,2,2⟩,⟨7,2,5,0,5⟩,⟨7,2,5,2,4⟩,⟨7,2,6,0,6⟩,⟨7,3,0,2,0⟩,⟨7,3,1,2,1⟩,⟨7,3,2,2,2⟩,⟨7,3,3,2,3⟩,⟨7,3,3,6,0⟩,⟨7,3,4,2,5⟩,⟨7,3,5,2,7⟩,⟨7,4,0,4,0⟩,⟨7,4,1,4,2⟩,⟨7,4,1,6,1⟩,⟨7,4,2,4,4⟩,⟨7,4,2,6,2⟩,⟨7,4,3,4,6⟩,⟨7,4,3,6,3⟩,⟨7,4,4,4,8⟩,⟨7,5,0,6,0⟩,⟨7,5,1,6,2⟩,⟨7,5,1,8,1⟩,⟨7,5,2,6,4⟩,⟨7,5,2,8,2⟩,⟨7,5,3,6,6⟩,⟨7,5,3,8,3⟩,⟨7,6,0,8,0⟩,⟨7,6,1,8,2⟩,⟨7,6,1,10,1⟩,⟨7,6,2,8,4⟩,⟨7,6,2,10,2⟩,⟨7,6,3,10,3⟩,⟨7,7,0,10,0⟩,⟨7,7,1,10,2⟩,⟨7,7,1,12,1⟩]
theorem eqB3 : ((T7B.table.get 3).filter (fun v => v.t==7))=B3 := by rfl
def B4 : List S := [⟨7,0,9,0,0⟩,⟨7,1,6,0,0⟩,⟨7,1,7,0,1⟩,⟨7,1,8,0,2⟩,⟨7,1,9,0,3⟩,⟨7,2,3,0,0⟩,⟨7,2,4,0,1⟩,⟨7,2,5,0,2⟩,⟨7,2,6,0,3⟩,⟨7,2,6,2,0⟩,⟨7,2,7,0,4⟩,⟨7,2,7,2,2⟩,⟨7,2,8,0,5⟩,⟨7,2,8,2,4⟩,⟨7,2,9,0,6⟩,⟨7,3,0,0,0⟩,⟨7,3,1,0,1⟩,⟨7,3,2,0,2⟩,⟨7,3,3,0,3⟩,⟨7,3,3,2,0⟩,⟨7,3,4,0,4⟩,⟨7,3,4,2,1⟩,⟨7,3,5,0,5⟩,⟨7,3,5,2,2⟩,⟨7,3,6,0,6⟩,⟨7,3,6,2,3⟩,⟨7,3,6,6,0⟩,⟨7,3,7,0,7⟩,⟨7,3,7,2,5⟩,⟨7,3,8,0,8⟩,⟨7,3,8,2,7⟩,⟨7,3,9,0,9⟩,⟨7,4,0,2,0⟩,⟨7,4,1,2,1⟩,⟨7,4,2,2,2⟩,⟨7,4,3,2,3⟩,⟨7,4,3,4,0⟩,⟨7,4,4,2,4⟩,⟨7,4,4,4,2⟩,⟨7,4,4,6,1⟩,⟨7,4,5,2,5⟩,⟨7,4,5,4,4⟩,⟨7,4,5,6,2⟩,⟨7,4,6,2,6⟩,⟨7,4,6,6,3⟩,⟨7,4,7,2,8⟩,⟨7,4,8,2,10⟩,⟨7,5,0,4,0⟩,⟨7,5,1,4,1⟩,⟨7,5,2,4,2⟩,⟨7,5,3,4,3⟩,⟨7,5,3,6,0⟩,⟨7,5,4,4,4⟩,⟨7,5,4,6,2⟩,⟨7,5,4,8,1⟩,⟨7,5,5,4,5⟩,⟨7,5,5,6,4⟩,⟨7,5,5,8,2⟩,⟨7,5,6,4,6⟩,⟨7,5,6,8,3⟩,⟨7,5,7,4,8⟩,⟨7,6,0,5,0⟩,⟨7,6,1,5,1⟩,⟨7,6,2,5,2⟩,⟨7,6,3,5,3⟩,⟨7,6,3,8,0⟩,⟨7,6,4,5,5⟩,⟨7,6,4,6,4⟩,⟨7,6,4,8,2⟩,⟨7,6,4,10,1⟩,⟨7,6,5,5,7⟩,⟨7,6,5,6,5⟩,⟨7,6,5,8,4⟩,⟨7,6,5,10,2⟩,⟨7,6,6,6,6⟩,⟨7,6,6,10,3⟩,⟨7,7,0,6,0⟩,⟨7,7,1,6,1⟩,⟨7,7,2,6,2⟩,⟨7,7,3,6,3⟩,⟨7,7,3,10,0⟩,⟨7,7,4,6,5⟩,⟨7,7,4,8,4⟩,⟨7,7,4,10,2⟩,⟨7,7,4,12,1⟩,⟨7,7,5,6,7⟩,⟨7,7,5,8,5⟩]
theorem eqB4 : ((T7B.table.get 4).filter (fun v => v.t==7))=B4 := by rfl
theorem j11 : joint 7 1 1 A2 B2=true := by decide
theorem c11 : joint 7 1 1 (T7A.table.get (colors 7 1)) (T7B.table.get (colors 7 1))=true := by
  apply prune; change joint 7 1 1 ((T7A.table.get 2).filter _) ((T7B.table.get 2).filter _)=true
  rw [eqA2,eqB2]; exact j11
theorem j12 : joint 7 1 2 A3 B2=true := by decide
theorem c12 : joint 7 1 2 (T7A.table.get (colors 7 2)) (T7B.table.get (colors 7 1))=true := by
  apply prune; change joint 7 1 2 ((T7A.table.get 3).filter _) ((T7B.table.get 2).filter _)=true
  rw [eqA3,eqB2]; exact j12
theorem j13 : joint 7 1 3 A2 B2=true := by decide
theorem c13 : joint 7 1 3 (T7A.table.get (colors 7 3)) (T7B.table.get (colors 7 1))=true := by
  apply prune; change joint 7 1 3 ((T7A.table.get 2).filter _) ((T7B.table.get 2).filter _)=true
  rw [eqA2,eqB2]; exact j13
theorem j14 : joint 7 1 4 A2 B2=true := by decide
theorem c14 : joint 7 1 4 (T7A.table.get (colors 7 4)) (T7B.table.get (colors 7 1))=true := by
  apply prune; change joint 7 1 4 ((T7A.table.get 2).filter _) ((T7B.table.get 2).filter _)=true
  rw [eqA2,eqB2]; exact j14
theorem j21 : joint 7 2 1 A2 B3=true := by decide
theorem c21 : joint 7 2 1 (T7A.table.get (colors 7 1)) (T7B.table.get (colors 7 2))=true := by
  apply prune; change joint 7 2 1 ((T7A.table.get 2).filter _) ((T7B.table.get 3).filter _)=true
  rw [eqA2,eqB3]; exact j21
theorem j22 : joint 7 2 2 A3 B3=true := by decide
theorem c22 : joint 7 2 2 (T7A.table.get (colors 7 2)) (T7B.table.get (colors 7 2))=true := by
  apply prune; change joint 7 2 2 ((T7A.table.get 3).filter _) ((T7B.table.get 3).filter _)=true
  rw [eqA3,eqB3]; exact j22
theorem j23 : joint 7 2 3 A2 B3=true := by decide
theorem c23 : joint 7 2 3 (T7A.table.get (colors 7 3)) (T7B.table.get (colors 7 2))=true := by
  apply prune; change joint 7 2 3 ((T7A.table.get 2).filter _) ((T7B.table.get 3).filter _)=true
  rw [eqA2,eqB3]; exact j23
theorem j31 : joint 7 3 1 A2 B2=true := by decide
theorem c31 : joint 7 3 1 (T7A.table.get (colors 7 1)) (T7B.table.get (colors 7 3))=true := by
  apply prune; change joint 7 3 1 ((T7A.table.get 2).filter _) ((T7B.table.get 2).filter _)=true
  rw [eqA2,eqB2]; exact j31
theorem j32 : joint 7 3 2 A3 B2=true := by decide
theorem c32 : joint 7 3 2 (T7A.table.get (colors 7 2)) (T7B.table.get (colors 7 3))=true := by
  apply prune; change joint 7 3 2 ((T7A.table.get 3).filter _) ((T7B.table.get 2).filter _)=true
  rw [eqA3,eqB2]; exact j32
theorem j41 : joint 7 4 1 A2 B2=true := by decide
theorem c41 : joint 7 4 1 (T7A.table.get (colors 7 1)) (T7B.table.get (colors 7 4))=true := by
  apply prune; change joint 7 4 1 ((T7A.table.get 2).filter _) ((T7B.table.get 2).filter _)=true
  rw [eqA2,eqB2]; exact j41
theorem checked (p q : Nat) (hp : 0<p) (hq : 0<q) (sum : p+q≤5) : joint 7 p q (T7A.table.get (colors 7 q)) (T7B.table.get (colors 7 p))=true := by
  rcases (show (p=1 ∧ q=1) ∨ (p=1 ∧ q=2) ∨ (p=1 ∧ q=3) ∨ (p=1 ∧ q=4) ∨ (p=2 ∧ q=1) ∨ (p=2 ∧ q=2) ∨ (p=2 ∧ q=3) ∨ (p=3 ∧ q=1) ∨ (p=3 ∧ q=2) ∨ (p=4 ∧ q=1) from by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c21
  · exact c22
  · exact c23
  · exact c31
  · exact c32
  · exact c41
end Cached8101.ScoreTable.T7Both
#print axioms Cached8101.ScoreTable.T7Both.checked
