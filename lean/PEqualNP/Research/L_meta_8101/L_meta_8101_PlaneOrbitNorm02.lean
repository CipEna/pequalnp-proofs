import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm01
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L2 : Array Nat := #[3]
def s1_0i : Array Nat := #[0,0,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,19,38]
def s1_0t (p : F) : Fin L2.size := ⟨(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : Array Nat)[p.val]! % 1,Nat.mod_lt _ (by decide)⟩
theorem s1_0 (p : F) (h : p ∉ pts 1) : ∃ t : Fin L2.size, Moves (insert p (pts 1)) (pts L2[t]) := by
  refine ⟨s1_0t p,checkedMove (catalog[s1_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 1 p = false → ∀ x : F, bit L2[s1_0t p] ((catalog[s1_0i[p.val]!]!).pt x) = (decide (x=p) || bit 1 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N2 : NormAt 2 L2 := by
  apply stepNorm N1
  intro r
  change Fin 1 at r
  fin_cases r
  · exact s1_0

end Cached8101.Plane21
