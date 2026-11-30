import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm03
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L4 : Array Nat := #[15,23,16403]
def s3_0i : Array Nat := #[0,0,0,0,0,53,54,55,56,57,58,46,59,56,60,61,62,63,64,63,65]
def s3_0t (p : F) : Fin L4.size := ⟨(#[0,0,0,0,1,1,0,1,1,0,0,1,0,0,1,1,1,1,0,0,0] : Array Nat)[p.val]! % 3,Nat.mod_lt _ (by decide)⟩
theorem s3_0 (p : F) (h : p ∉ pts 7) : ∃ t : Fin L4.size, Moves (insert p (pts 7)) (pts L4[t]) := by
  refine ⟨s3_0t p,checkedMove (catalog[s3_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 7 p = false → ∀ x : F, bit L4[s3_0t p] ((catalog[s3_0i[p.val]!]!).pt x) = (decide (x=p) || bit 7 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s3_1i : Array Nat := #[0,0,0,66,0,67,68,42,69,70,71,72,73,74,0,75,76,77,78,79,52]
def s3_1t (p : F) : Fin L4.size := ⟨(#[0,0,1,1,0,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1] : Array Nat)[p.val]! % 3,Nat.mod_lt _ (by decide)⟩
theorem s3_1 (p : F) (h : p ∉ pts 19) : ∃ t : Fin L4.size, Moves (insert p (pts 19)) (pts L4[t]) := by
  refine ⟨s3_1t p,checkedMove (catalog[s3_1i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 19 p = false → ∀ x : F, bit L4[s3_1t p] ((catalog[s3_1i[p.val]!]!).pt x) = (decide (x=p) || bit 19 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N4 : NormAt 4 L4 := by
  apply stepNorm N3
  intro r
  change Fin 2 at r
  fin_cases r
  · exact s3_0
  · exact s3_1

end Cached8101.Plane21
