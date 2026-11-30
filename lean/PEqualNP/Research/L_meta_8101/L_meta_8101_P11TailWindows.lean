import PEqualNP.Research.L_meta_8101.L_meta_8101_P11HistogramBound
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Spill
namespace Cached8101.Cross.Density
open SixCore (core coreMem)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
/-- Each tuple gives oriented core sizes, a crossing total, and a bound
on the sum of the excess joint holder counts at the actual tagged mates. -/
def tailWindows : List (Nat×Nat×Nat×Nat) :=
  [(9,9,14,3),(9,10,15,2),(10,9,15,3),(10,10,15,1),(9,11,15,2),(11,9,15,1),(10,10,16,2)]
theorem windowsChecked : ∀w∈tailWindows,Tested w.1 w.2.1 w.2.2.1 w.2.2.2:=by
  intro w mem; simp only [tailWindows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem jointTail (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {c} {R : ProfileRoute K f c} (F : FreeRoute K f c R) {t : Nat}
    (known : ((core K.A K.B c).card,(core K.A K.B (!c)).card,edges (core K.A K.B c) (core K.A K.B (!c)),t)∈tailWindows) :
    (∑p∈tagged f c,((F.jointHolders p).card-2))≤t:=by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  exact (F.jointMass ho pref (fun n=>n-2) (fun _ _ le => Nat.sub_le_sub_right le 2)).trans
    (tailBound ap bp (windowsChecked _ known))
end Cached8101.Cross.Density
#print axioms Cached8101.Cross.Density.jointTail
