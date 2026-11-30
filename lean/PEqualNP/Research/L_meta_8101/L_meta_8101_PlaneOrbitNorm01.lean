import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitCatalog
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L0 : Array Nat := #[0]
theorem N0 : NormAt 0 L0 := emptyNorm
def L1 : Array Nat := #[1]
def s0_0i : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
def s0_0t (p : F) : Fin L1.size := ⟨(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : Array Nat)[p.val]! % 1,Nat.mod_lt _ (by decide)⟩
theorem s0_0 (p : F) (h : p ∉ pts 0) : ∃ t : Fin L1.size, Moves (insert p (pts 0)) (pts L1[t]) := by
  refine ⟨s0_0t p,checkedMove (catalog[s0_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 0 p = false → ∀ x : F, bit L1[s0_0t p] ((catalog[s0_0i[p.val]!]!).pt x) = (decide (x=p) || bit 0 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N1 : NormAt 1 L1 := by
  apply stepNorm N0
  intro r
  change Fin 1 at r
  fin_cases r
  · exact s0_0

end Cached8101.Plane21
