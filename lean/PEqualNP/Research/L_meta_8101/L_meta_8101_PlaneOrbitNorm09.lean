import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm08
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L9 : Array Nat := #[511,767,4351,16639,65791,131327,4735,33407,66175,524927,12415,82047,278655,196735,4927,33503,344159]
def s8_0i : Array Nat := #[0,0,0,0,0,0,0,0,0,0,232,174,0,293,0,174,0,0,174,174,65]
def s8_0t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,0,0,0,1,0,0,2,2,3,1,4,5,3,5,0] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_0 (p : F) (h : p ∉ pts 255) : ∃ t : Fin L9.size, Moves (insert p (pts 255)) (pts L9[t]) := by
  refine ⟨s8_0t p,checkedMove (catalog[s8_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 255 p = false → ∀ x : F, bit L9[s8_0t p] ((catalog[s8_0i[p.val]!]!).pt x) = (decide (x=p) || bit 255 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_1i : Array Nat := #[0,0,0,0,0,0,0,0,231,0,232,81,0,294,295,0,0,173,296,0,297]
def s8_1t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,0,1,4,0,4,0,6,6,5,7,8,5,5,9,0] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_1 (p : F) (h : p ∉ pts 639) : ∃ t : Fin L9.size, Moves (insert p (pts 639)) (pts L9[t]) := by
  refine ⟨s8_1t p,checkedMove (catalog[s8_1i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 639 p = false → ∀ x : F, bit L9[s8_1t p] ((catalog[s8_1i[p.val]!]!).pt x) = (decide (x=p) || bit 639 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_2i : Array Nat := #[0,0,0,0,0,0,0,0,231,0,298,299,0,0,300,174,301,302,303,304,248]
def s8_2t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,0,2,3,6,2,3,0,10,3,6,6,3,3,3,2] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_2 (p : F) (h : p ∉ pts 4223) : ∃ t : Fin L9.size, Moves (insert p (pts 4223)) (pts L9[t]) := by
  refine ⟨s8_2t p,checkedMove (catalog[s8_2i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 4223 p = false → ∀ x : F, bit L9[s8_2t p] ((catalog[s8_2i[p.val]!]!).pt x) = (decide (x=p) || bit 4223 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_3i : Array Nat := #[0,0,0,0,0,0,0,0,238,295,305,233,300,267,0,306,0,307,0,308,259]
def s8_3t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,0,3,1,5,5,5,3,3,0,5,11,5,12,5,1] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_3 (p : F) (h : p ∉ pts 16511) : ∃ t : Fin L9.size, Moves (insert p (pts 16511)) (pts L9[t]) := by
  refine ⟨s8_3t p,checkedMove (catalog[s8_3i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 16511 p = false → ∀ x : F, bit L9[s8_3t p] ((catalog[s8_3i[p.val]!]!).pt x) = (decide (x=p) || bit 16511 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_4i : Array Nat := #[0,0,0,0,0,0,0,0,231,0,232,309,301,234,0,174,0,0,174,174,65]
def s8_4t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,0,4,5,8,5,5,6,6,11,8,0,13,11,13,5] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_4 (p : F) (h : p ∉ pts 65663) : ∃ t : Fin L9.size, Moves (insert p (pts 65663)) (pts L9[t]) := by
  refine ⟨s8_4t p,checkedMove (catalog[s8_4i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 65663 p = false → ∀ x : F, bit L9[s8_4t p] ((catalog[s8_4i[p.val]!]!).pt x) = (decide (x=p) || bit 65663 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_5i : Array Nat := #[0,0,0,0,0,0,0,0,310,173,311,312,302,168,307,174,0,0,313,307,259]
def s8_5t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,0,5,0,5,0,3,3,3,5,9,13,0,5,13,3] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_5 (p : F) (h : p ∉ pts 131199) : ∃ t : Fin L9.size, Moves (insert p (pts 131199)) (pts L9[t]) := by
  refine ⟨s8_5t p,checkedMove (catalog[s8_5i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 131199 p = false → ∀ x : F, bit L9[s8_5t p] ((catalog[s8_5i[p.val]!]!).pt x) = (decide (x=p) || bit 131199 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_6i : Array Nat := #[0,0,0,0,0,0,231,314,0,0,236,315,0,237,316,317,318,319,296,242,320]
def s8_6t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,4,4,0,0,4,4,14,4,4,4,4,4,4,4,4] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_6 (p : F) (h : p ∉ pts 831) : ∃ t : Fin L9.size, Moves (insert p (pts 831)) (pts L9[t]) := by
  refine ⟨s8_6t p,checkedMove (catalog[s8_6i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 831 p = false → ∀ x : F, bit L9[s8_6t p] ((catalog[s8_6i[p.val]!]!).pt x) = (decide (x=p) || bit 831 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_7i : Array Nat := #[0,0,0,0,0,0,231,321,0,0,236,322,0,323,324,239,325,326,250,327,328]
def s8_7t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,3,6,0,14,3,6,0,3,6,6,6,6,6,3,6] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_7 (p : F) (h : p ∉ pts 4415) : ∃ t : Fin L9.size, Moves (insert p (pts 4415)) (pts L9[t]) := by
  refine ⟨s8_7t p,checkedMove (catalog[s8_7i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 4415 p = false → ∀ x : F, bit L9[s8_7t p] ((catalog[s8_7i[p.val]!]!).pt x) = (decide (x=p) || bit 4415 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_8i : Array Nat := #[0,0,0,0,0,0,0,329,330,253,331,332,246,333,0,255,0,256,257,334,259]
def s8_8t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,0,11,9,9,9,11,11,14,9,0,11,0,11,11,9,9] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_8 (p : F) (h : p ∉ pts 81983) : ∃ t : Fin L9.size, Moves (insert p (pts 81983)) (pts L9[t]) := by
  refine ⟨s8_8t p,checkedMove (catalog[s8_8i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 81983 p = false → ∀ x : F, bit L9[s8_8t p] ((catalog[s8_8i[p.val]!]!).pt x) = (decide (x=p) || bit 81983 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_9i : Array Nat := #[0,0,0,0,0,0,0,0,335,0,68,262,336,337,338,0,339,340,341,342,117]
def s8_9t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,1,0,0,7,0,7,1,1,1,1,15,7,1,1,7,1] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_9 (p : F) (h : p ∉ pts 735) : ∃ t : Fin L9.size, Moves (insert p (pts 735)) (pts L9[t]) := by
  refine ⟨s8_9t p,checkedMove (catalog[s8_9i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 735 p = false → ∀ x : F, bit L9[s8_9t p] ((catalog[s8_9i[p.val]!]!).pt x) = (decide (x=p) || bit 735 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_10i : Array Nat := #[0,0,0,0,0,0,0,0,343,339,261,344,171,172,263,345,0,346,264,265,117]
def s8_10t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,4,0,0,8,7,8,8,4,4,11,7,0,8,11,8,8] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_10 (p : F) (h : p ∉ pts 65759) : ∃ t : Fin L9.size, Moves (insert p (pts 65759)) (pts L9[t]) := by
  refine ⟨s8_10t p,checkedMove (catalog[s8_10i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 65759 p = false → ∀ x : F, bit L9[s8_10t p] ((catalog[s8_10i[p.val]!]!).pt x) = (decide (x=p) || bit 65759 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_11i : Array Nat := #[0,0,0,0,0,0,0,263,170,266,68,189,107,267,0,268,0,269,0,175,270]
def s8_11t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,11,0,11,11,11,11,11,11,11,0,11,0,11,16,11,11] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_11 (p : F) (h : p ∉ pts 82015) : ∃ t : Fin L9.size, Moves (insert p (pts 82015)) (pts L9[t]) := by
  refine ⟨s8_11t p,checkedMove (catalog[s8_11i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 82015 p = false → ∀ x : F, bit L9[s8_11t p] ((catalog[s8_11i[p.val]!]!).pt x) = (decide (x=p) || bit 82015 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s8_12i : Array Nat := #[0,0,0,0,0,0,0,347,348,349,350,351,107,352,0,353,0,354,0,355,356]
def s8_12t (p : F) : Fin L9.size := ⟨(#[0,0,0,0,0,12,0,12,12,12,12,12,12,12,0,12,16,12,0,12,12] : Array Nat)[p.val]! % 17,Nat.mod_lt _ (by decide)⟩
theorem s8_12 (p : F) (h : p ∉ pts 278623) : ∃ t : Fin L9.size, Moves (insert p (pts 278623)) (pts L9[t]) := by
  refine ⟨s8_12t p,checkedMove (catalog[s8_12i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 278623 p = false → ∀ x : F, bit L9[s8_12t p] ((catalog[s8_12i[p.val]!]!).pt x) = (decide (x=p) || bit 278623 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N9 : NormAt 9 L9 := by
  apply stepNorm N8
  intro r
  change Fin 13 at r
  fin_cases r
  · exact s8_0
  · exact s8_1
  · exact s8_2
  · exact s8_3
  · exact s8_4
  · exact s8_5
  · exact s8_6
  · exact s8_7
  · exact s8_8
  · exact s8_9
  · exact s8_10
  · exact s8_11
  · exact s8_12

end Cached8101.Plane21
