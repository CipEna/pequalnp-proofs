import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm04
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L5 : Array Nat := #[31,271,1039,16407,81939]
def s4_0i : Array Nat := #[0,0,0,0,0,80,81,82,0,83,0,84,85,86,87,88,83,89,90,91,65]
def s4_0t (p : F) : Fin L5.size := ⟨(#[0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,1,1,0,0,2,0] : Array Nat)[p.val]! % 5,Nat.mod_lt _ (by decide)⟩
theorem s4_0 (p : F) (h : p ∉ pts 15) : ∃ t : Fin L5.size, Moves (insert p (pts 15)) (pts L5[t]) := by
  refine ⟨s4_0t p,checkedMove (catalog[s4_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 15 p = false → ∀ x : F, bit L5[s4_0t p] ((catalog[s4_0i[p.val]!]!).pt x) = (decide (x=p) || bit 15 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s4_1i : Array Nat := #[0,0,0,0,0,92,93,94,95,96,97,98,59,99,0,100,101,102,103,104,105]
def s4_1t (p : F) : Fin L5.size := ⟨(#[0,0,0,0,0,1,0,1,1,1,1,1,0,1,3,1,3,1,0,0,0] : Array Nat)[p.val]! % 5,Nat.mod_lt _ (by decide)⟩
theorem s4_1 (p : F) (h : p ∉ pts 23) : ∃ t : Fin L5.size, Moves (insert p (pts 23)) (pts L5[t]) := by
  refine ⟨s4_1t p,checkedMove (catalog[s4_1i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 23 p = false → ∀ x : F, bit L5[s4_1t p] ((catalog[s4_1i[p.val]!]!).pt x) = (decide (x=p) || bit 23 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s4_2i : Array Nat := #[0,0,0,106,0,67,107,42,108,109,110,72,111,112,0,113,0,114,115,48,52]
def s4_2t (p : F) : Fin L5.size := ⟨(#[0,0,3,3,0,3,3,3,3,3,3,3,3,3,0,3,4,3,3,3,3] : Array Nat)[p.val]! % 5,Nat.mod_lt _ (by decide)⟩
theorem s4_2 (p : F) (h : p ∉ pts 16403) : ∃ t : Fin L5.size, Moves (insert p (pts 16403)) (pts L5[t]) := by
  refine ⟨s4_2t p,checkedMove (catalog[s4_2i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 16403 p = false → ∀ x : F, bit L5[s4_2t p] ((catalog[s4_2i[p.val]!]!).pt x) = (decide (x=p) || bit 16403 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N5 : NormAt 5 L5 := by
  apply stepNorm N4
  intro r
  change Fin 3 at r
  fin_cases r
  · exact s4_0
  · exact s4_1
  · exact s4_2

end Cached8101.Plane21
