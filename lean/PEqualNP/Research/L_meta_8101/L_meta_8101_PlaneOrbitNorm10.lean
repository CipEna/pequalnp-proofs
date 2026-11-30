import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm09
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L10 : Array Nat := #[1023,1535,2559,8703,262655,33535,131839,525055,12543,69887,82175,278783,196863,655615,12927,37503,344191,721023]
def s9_0i : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,357,0,358,231,359,360,0,231,65]
def s9_0t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,0,0,0,1,2,1,3,1,1,0,0,4,4,0] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_0 (p : F) (h : p ∉ pts 511) : ∃ t : Fin L10.size, Moves (insert p (pts 511)) (pts L10[t]) := by
  refine ⟨s9_0t p,checkedMove (catalog[s9_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 511 p = false → ∀ x : F, bit L10[s9_0t p] ((catalog[s9_0i[p.val]!]!).pt x) = (decide (x=p) || bit 511 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_1i : Array Nat := #[0,0,0,0,0,0,0,0,0,0,361,309,362,363,364,0,365,0,366,0,65]
def s9_1t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,5,0,6,1,7,1] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_1 (p : F) (h : p ∉ pts 767) : ∃ t : Fin L10.size, Moves (insert p (pts 767)) (pts L10[t]) := by
  refine ⟨s9_1t p,checkedMove (catalog[s9_1i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 767 p = false → ∀ x : F, bit L10[s9_1t p] ((catalog[s9_1i[p.val]!]!).pt x) = (decide (x=p) || bit 767 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_2i : Array Nat := #[0,0,0,0,0,0,0,0,357,362,134,367,0,0,368,369,0,370,243,371,65]
def s9_2t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,0,1,1,3,1,0,8,8,1,9,1,8,1,3] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_2 (p : F) (h : p ∉ pts 4351) : ∃ t : Fin L10.size, Moves (insert p (pts 4351)) (pts L10[t]) := by
  refine ⟨s9_2t p,checkedMove (catalog[s9_2i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 4351 p = false → ∀ x : F, bit L10[s9_2t p] ((catalog[s9_2i[p.val]!]!).pt x) = (decide (x=p) || bit 4351 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_3i : Array Nat := #[0,0,0,0,0,0,0,0,358,364,294,174,368,372,0,373,0,374,0,375,376]
def s9_3t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,0,1,1,4,4,8,8,0,1,10,4,11,4,1] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_3 (p : F) (h : p ∉ pts 16639) : ∃ t : Fin L10.size, Moves (insert p (pts 16639)) (pts L10[t]) := by
  refine ⟨s9_3t p,checkedMove (catalog[s9_3i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 16639 p = false → ∀ x : F, bit L10[s9_3t p] ((catalog[s9_3i[p.val]!]!).pt x) = (decide (x=p) || bit 16639 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_4i : Array Nat := #[0,0,0,0,0,0,0,0,359,365,377,378,0,293,0,379,0,0,174,174,380]
def s9_4t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,0,0,0,0,0,9,9,10,0,0,12,10,12,0] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_4 (p : F) (h : p ∉ pts 65791) : ∃ t : Fin L10.size, Moves (insert p (pts 65791)) (pts L10[t]) := by
  refine ⟨s9_4t p,checkedMove (catalog[s9_4i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 65791 p = false → ∀ x : F, bit L10[s9_4t p] ((catalog[s9_4i[p.val]!]!).pt x) = (decide (x=p) || bit 65791 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_5i : Array Nat := #[0,0,0,0,0,0,0,0,360,0,311,381,370,382,374,174,0,0,383,0,65]
def s9_5t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,0,0,6,0,4,1,1,4,7,12,0,4,13,4] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_5 (p : F) (h : p ∉ pts 131327) : ∃ t : Fin L10.size, Moves (insert p (pts 131327)) (pts L10[t]) := by
  refine ⟨s9_5t p,checkedMove (catalog[s9_5i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 131327 p = false → ∀ x : F, bit L10[s9_5t p] ((catalog[s9_5i[p.val]!]!).pt x) = (decide (x=p) || bit 131327 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_6i : Array Nat := #[0,0,0,0,0,0,0,362,231,0,298,315,0,0,384,0,385,386,93,304,176]
def s9_6t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,1,10,0,9,4,0,14,4,15,15,4,4,10,1] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_6 (p : F) (h : p ∉ pts 4735) : ∃ t : Fin L10.size, Moves (insert p (pts 4735)) (pts L10[t]) := by
  refine ⟨s9_6t p,checkedMove (catalog[s9_6i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 4735 p = false → ∀ x : F, bit L10[s9_6t p] ((catalog[s9_6i[p.val]!]!).pt x) = (decide (x=p) || bit 4735 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_7i : Array Nat := #[0,0,0,0,0,0,0,0,170,0,387,388,0,389,390,0,391,392,393,394,270]
def s9_7t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,5,0,0,0,0,15,15,0,0,15,7,0,7,0] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_7 (p : F) (h : p ∉ pts 33407) : ∃ t : Fin L10.size, Moves (insert p (pts 33407)) (pts L10[t]) := by
  refine ⟨s9_7t p,checkedMove (catalog[s9_7i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 33407 p = false → ∀ x : F, bit L10[s9_7t p] ((catalog[s9_7i[p.val]!]!).pt x) = (decide (x=p) || bit 33407 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_8i : Array Nat := #[0,0,0,0,0,0,0,365,395,0,396,315,385,234,295,391,0,397,296,398,399]
def s9_8t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,0,12,0,12,0,15,15,13,15,0,12,13,13,0] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_8 (p : F) (h : p ∉ pts 66175) : ∃ t : Fin L10.size, Moves (insert p (pts 66175)) (pts L10[t]) := by
  refine ⟨s9_8t p,checkedMove (catalog[s9_8i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 66175 p = false → ∀ x : F, bit L10[s9_8t p] ((catalog[s9_8i[p.val]!]!).pt x) = (decide (x=p) || bit 66175 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_9i : Array Nat := #[0,0,0,0,0,0,0,0,242,0,305,81,304,400,401,394,398,173,402,0,403]
def s9_9t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,7,10,0,10,2,10,10,7,7,13,13,7,0,2] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_9 (p : F) (h : p ∉ pts 524927) : ∃ t : Fin L10.size, Moves (insert p (pts 524927)) (pts L10[t]) := by
  refine ⟨s9_9t p,checkedMove (catalog[s9_9i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 524927 p = false → ∀ x : F, bit L10[s9_9t p] ((catalog[s9_9i[p.val]!]!).pt x) = (decide (x=p) || bit 524927 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_10i : Array Nat := #[0,0,0,0,0,0,0,0,404,0,405,406,0,0,407,174,406,408,67,409,410]
def s9_10t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,8,8,14,8,8,0,0,8,14,14,8,8,8,8] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_10 (p : F) (h : p ∉ pts 12415) : ∃ t : Fin L10.size, Moves (insert p (pts 12415)) (pts L10[t]) := by
  refine ⟨s9_10t p,checkedMove (catalog[s9_10i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 12415 p = false → ∀ x : F, bit L10[s9_10t p] ((catalog[s9_10i[p.val]!]!).pt x) = (decide (x=p) || bit 12415 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_11i : Array Nat := #[0,0,0,0,0,0,0,0,238,295,232,233,300,267,0,411,0,307,0,412,259]
def s9_11t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,10,7,13,13,13,10,10,0,13,0,13,16,13,7] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_11 (p : F) (h : p ∉ pts 82047) : ∃ t : Fin L10.size, Moves (insert p (pts 82047)) (pts L10[t]) := by
  refine ⟨s9_11t p,checkedMove (catalog[s9_11i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 82047 p = false → ∀ x : F, bit L10[s9_11t p] ((catalog[s9_11i[p.val]!]!).pt x) = (decide (x=p) || bit 82047 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_12i : Array Nat := #[0,0,0,0,0,0,0,0,238,296,305,233,300,413,0,414,0,415,0,416,259]
def s9_12t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,11,6,6,6,6,11,11,0,6,16,6,0,6,6] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_12 (p : F) (h : p ∉ pts 278655) : ∃ t : Fin L10.size, Moves (insert p (pts 278655)) (pts L10[t]) := by
  refine ⟨s9_12t p,checkedMove (catalog[s9_12i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 278655 p = false → ∀ x : F, bit L10[s9_12t p] ((catalog[s9_12i[p.val]!]!).pt x) = (decide (x=p) || bit 278655 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_13i : Array Nat := #[0,0,0,0,0,0,0,0,310,397,311,417,418,419,307,420,0,0,313,0,421]
def s9_13t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,0,12,4,12,4,4,4,4,13,13,0,0,13,17,4] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_13 (p : F) (h : p ∉ pts 196735) : ∃ t : Fin L10.size, Moves (insert p (pts 196735)) (pts L10[t]) := by
  refine ⟨s9_13t p,checkedMove (catalog[s9_13i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 196735 p = false → ∀ x : F, bit L10[s9_13t p] ((catalog[s9_13i[p.val]!]!).pt x) = (decide (x=p) || bit 196735 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_14i : Array Nat := #[0,0,0,0,0,0,231,361,0,0,236,422,0,323,423,424,425,426,427,327,428]
def s9_14t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,0,10,10,0,0,10,10,0,10,10,10,10,10,10,10,10] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_14 (p : F) (h : p ∉ pts 4927) : ∃ t : Fin L10.size, Moves (insert p (pts 4927)) (pts L10[t]) := by
  refine ⟨s9_14t p,checkedMove (catalog[s9_14i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 4927 p = false → ∀ x : F, bit L10[s9_14t p] ((catalog[s9_14i[p.val]!]!).pt x) = (decide (x=p) || bit 4927 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_15i : Array Nat := #[0,0,0,0,0,0,0,0,429,0,430,431,432,433,434,0,345,340,435,436,437]
def s9_15t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,5,0,0,5,0,5,5,5,5,5,0,5,5,5,5,5] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_15 (p : F) (h : p ∉ pts 33503) : ∃ t : Fin L10.size, Moves (insert p (pts 33503)) (pts L10[t]) := by
  refine ⟨s9_15t p,checkedMove (catalog[s9_15i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 33503 p = false → ∀ x : F, bit L10[s9_15t p] ((catalog[s9_15i[p.val]!]!).pt x) = (decide (x=p) || bit 33503 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s9_16i : Array Nat := #[0,0,0,0,0,0,0,347,348,349,350,351,107,352,0,353,0,354,0,355,356]
def s9_16t (p : F) : Fin L10.size := ⟨(#[0,0,0,0,0,16,0,16,16,16,16,16,16,16,0,16,0,16,0,16,16] : Array Nat)[p.val]! % 18,Nat.mod_lt _ (by decide)⟩
theorem s9_16 (p : F) (h : p ∉ pts 344159) : ∃ t : Fin L10.size, Moves (insert p (pts 344159)) (pts L10[t]) := by
  refine ⟨s9_16t p,checkedMove (catalog[s9_16i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 344159 p = false → ∀ x : F, bit L10[s9_16t p] ((catalog[s9_16i[p.val]!]!).pt x) = (decide (x=p) || bit 344159 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N10 : NormAt 10 L10 := by
  apply stepNorm N9
  intro r
  change Fin 17 at r
  fin_cases r
  · exact s9_0
  · exact s9_1
  · exact s9_2
  · exact s9_3
  · exact s9_4
  · exact s9_5
  · exact s9_6
  · exact s9_7
  · exact s9_8
  · exact s9_9
  · exact s9_10
  · exact s9_11
  · exact s9_12
  · exact s9_13
  · exact s9_14
  · exact s9_15
  · exact s9_16

end Cached8101.Plane21
