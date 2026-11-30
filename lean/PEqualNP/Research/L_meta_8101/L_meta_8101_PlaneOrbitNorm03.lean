import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm02
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L3 : Array Nat := #[7,19]
def s2_0i : Array Nat := #[0,0,0,39,0,40,41,42,43,44,45,46,31,47,48,49,35,50,37,51,52]
def s2_0t (p : F) : Fin L3.size := ⟨(#[0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0] : Array Nat)[p.val]! % 2,Nat.mod_lt _ (by decide)⟩
theorem s2_0 (p : F) (h : p ∉ pts 3) : ∃ t : Fin L3.size, Moves (insert p (pts 3)) (pts L3[t]) := by
  refine ⟨s2_0t p,checkedMove (catalog[s2_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 3 p = false → ∀ x : F, bit L3[s2_0t p] ((catalog[s2_0i[p.val]!]!).pt x) = (decide (x=p) || bit 3 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N3 : NormAt 3 L3 := by
  apply stepNorm N2
  intro r
  change Fin 1 at r
  fin_cases r
  · exact s2_0

end Cached8101.Plane21
