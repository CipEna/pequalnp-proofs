import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm05
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L6 : Array Nat := #[63,95,159,16415,65567,33039,525327,81943]
def s5_0i : Array Nat := #[0,0,0,0,0,0,0,0,116,117,118,119,120,121,0,122,0,123,124,116,65]
def s5_0t (p : F) : Fin L6.size := ⟨(#[0,0,0,0,0,0,1,2,2,2,0,0,0,2,3,2,4,2,1,0,0] : Array Nat)[p.val]! % 8,Nat.mod_lt _ (by decide)⟩
theorem s5_0 (p : F) (h : p ∉ pts 31) : ∃ t : Fin L6.size, Moves (insert p (pts 31)) (pts L6[t]) := by
  refine ⟨s5_0t p,checkedMove (catalog[s5_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 31 p = false → ∀ x : F, bit L6[s5_0t p] ((catalog[s5_0i[p.val]!]!).pt x) = (decide (x=p) || bit 31 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s5_1i : Array Nat := #[0,0,0,0,116,80,125,82,0,83,126,84,85,127,128,0,129,130,131,132,133]
def s5_1t (p : F) : Fin L6.size := ⟨(#[0,0,0,0,2,2,2,4,0,4,0,4,4,2,2,5,5,2,2,0,2] : Array Nat)[p.val]! % 8,Nat.mod_lt _ (by decide)⟩
theorem s5_1 (p : F) (h : p ∉ pts 271) : ∃ t : Fin L6.size, Moves (insert p (pts 271)) (pts L6[t]) := by
  refine ⟨s5_1t p,checkedMove (catalog[s5_1i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 271 p = false → ∀ x : F, bit L6[s5_1t p] ((catalog[s5_1i[p.val]!]!).pt x) = (decide (x=p) || bit 271 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s5_2i : Array Nat := #[0,0,0,0,118,134,135,136,126,137,0,138,139,140,141,142,143,144,145,0,146]
def s5_2t (p : F) : Fin L6.size := ⟨(#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0] : Array Nat)[p.val]! % 8,Nat.mod_lt _ (by decide)⟩
theorem s5_2 (p : F) (h : p ∉ pts 1039) : ∃ t : Fin L6.size, Moves (insert p (pts 1039)) (pts L6[t]) := by
  refine ⟨s5_2t p,checkedMove (catalog[s5_2i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 1039 p = false → ∀ x : F, bit L6[s5_2t p] ((catalog[s5_2i[p.val]!]!).pt x) = (decide (x=p) || bit 1039 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s5_3i : Array Nat := #[0,0,0,0,0,147,60,148,149,150,151,152,59,153,0,33,0,154,155,104,105]
def s5_3t (p : F) : Fin L6.size := ⟨(#[0,0,0,3,0,4,3,4,4,4,4,4,4,4,0,4,7,4,3,4,4] : Array Nat)[p.val]! % 8,Nat.mod_lt _ (by decide)⟩
theorem s5_3 (p : F) (h : p ∉ pts 16407) : ∃ t : Fin L6.size, Moves (insert p (pts 16407)) (pts L6[t]) := by
  refine ⟨s5_3t p,checkedMove (catalog[s5_3i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 16407 p = false → ∀ x : F, bit L6[s5_3t p] ((catalog[s5_3i[p.val]!]!).pt x) = (decide (x=p) || bit 16407 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s5_4i : Array Nat := #[0,0,0,106,0,156,107,42,23,109,157,35,76,112,0,158,0,77,14,159,160]
def s5_4t (p : F) : Fin L6.size := ⟨(#[0,0,7,7,0,7,7,7,7,7,7,7,7,7,0,7,0,7,7,7,7] : Array Nat)[p.val]! % 8,Nat.mod_lt _ (by decide)⟩
theorem s5_4 (p : F) (h : p ∉ pts 81939) : ∃ t : Fin L6.size, Moves (insert p (pts 81939)) (pts L6[t]) := by
  refine ⟨s5_4t p,checkedMove (catalog[s5_4i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 81939 p = false → ∀ x : F, bit L6[s5_4t p] ((catalog[s5_4i[p.val]!]!).pt x) = (decide (x=p) || bit 81939 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N6 : NormAt 6 L6 := by
  apply stepNorm N5
  intro r
  change Fin 5 at r
  fin_cases r
  · exact s5_0
  · exact s5_1
  · exact s5_2
  · exact s5_3
  · exact s5_4

end Cached8101.Plane21
