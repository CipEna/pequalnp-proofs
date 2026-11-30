import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm07
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L8 : Array Nat := #[255,639,4223,16511,65663,131199,831,4415,81983,735,65759,82015,278623]
def s7_0i : Array Nat := #[0,0,0,0,0,0,0,0,231,0,232,233,0,234,0,174,0,0,174,174,65]
def s7_0t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,0,0,0,0,1,0,0,2,2,3,1,4,5,3,5,0] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_0 (p : F) (h : p ∉ pts 127) : ∃ t : Fin L8.size, Moves (insert p (pts 127)) (pts L8[t]) := by
  refine ⟨s7_0t p,checkedMove (catalog[s7_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 127 p = false → ∀ x : F, bit L8[s7_0t p] ((catalog[s7_0i[p.val]!]!).pt x) = (decide (x=p) || bit 127 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_1i : Array Nat := #[0,0,0,0,0,0,231,235,0,0,236,164,0,237,238,239,240,241,169,242,65]
def s7_1t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,0,0,1,0,6,0,1,7,0,1,1,1,1,1,0,1] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_1 (p : F) (h : p ∉ pts 319) : ∃ t : Fin L8.size, Moves (insert p (pts 319)) (pts L8[t]) := by
  refine ⟨s7_1t p,checkedMove (catalog[s7_1i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 319 p = false → ∀ x : F, bit L8[s7_1t p] ((catalog[s7_1i[p.val]!]!).pt x) = (decide (x=p) || bit 319 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_2i : Array Nat := #[0,0,0,0,0,0,0,243,0,244,163,245,0,67,246,247,248,249,250,251,249]
def s7_2t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,0,2,2,7,7,2,2,0,2,7,7,7,7,2,2,2] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_2 (p : F) (h : p ∉ pts 4159) : ∃ t : Fin L8.size, Moves (insert p (pts 4159)) (pts L8[t]) := by
  refine ⟨s7_2t p,checkedMove (catalog[s7_2i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 4159 p = false → ∀ x : F, bit L8[s7_2t p] ((catalog[s7_2i[p.val]!]!).pt x) = (decide (x=p) || bit 4159 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_3i : Array Nat := #[0,0,0,0,0,0,0,252,238,253,163,164,246,254,0,255,0,256,257,258,259]
def s7_3t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,0,3,5,1,1,4,4,7,5,0,4,8,4,3,1,1] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_3 (p : F) (h : p ∉ pts 16447) : ∃ t : Fin L8.size, Moves (insert p (pts 16447)) (pts L8[t]) := by
  refine ⟨s7_3t p,checkedMove (catalog[s7_3i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 16447 p = false → ∀ x : F, bit L8[s7_3t p] ((catalog[s7_3i[p.val]!]!).pt x) = (decide (x=p) || bit 16447 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_4i : Array Nat := #[0,0,0,0,0,0,0,0,260,0,261,262,171,172,263,174,0,173,264,265,117]
def s7_4t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,0,0,0,1,9,1,1,0,0,3,9,10,1,3,1,1] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_4 (p : F) (h : p ∉ pts 223) : ∃ t : Fin L8.size, Moves (insert p (pts 223)) (pts L8[t]) := by
  refine ⟨s7_4t p,checkedMove (catalog[s7_4i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 223 p = false → ∀ x : F, bit L8[s7_4t p] ((catalog[s7_4i[p.val]!]!).pt x) = (decide (x=p) || bit 223 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_5i : Array Nat := #[0,0,0,0,0,0,0,263,170,266,68,189,107,267,0,268,0,269,0,175,270]
def s7_5t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,3,0,3,3,3,3,3,3,3,0,3,11,3,12,3,3] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_5 (p : F) (h : p ∉ pts 16479) : ∃ t : Fin L8.size, Moves (insert p (pts 16479)) (pts L8[t]) := by
  refine ⟨s7_5t p,checkedMove (catalog[s7_5i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 16479 p = false → ∀ x : F, bit L8[s7_5t p] ((catalog[s7_5i[p.val]!]!).pt x) = (decide (x=p) || bit 16479 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_6i : Array Nat := #[0,0,0,0,0,0,0,0,170,81,68,81,171,172,0,68,0,173,174,175,176]
def s7_6t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,4,0,10,4,10,4,4,4,4,11,10,0,4,11,4,4] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_6 (p : F) (h : p ∉ pts 65631) : ∃ t : Fin L8.size, Moves (insert p (pts 65631)) (pts L8[t]) := by
  refine ⟨s7_6t p,checkedMove (catalog[s7_6i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 65631 p = false → ∀ x : F, bit L8[s7_6t p] ((catalog[s7_6i[p.val]!]!).pt x) = (decide (x=p) || bit 65631 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_7i : Array Nat := #[0,0,0,0,0,235,260,0,0,177,271,178,179,8,272,273,274,275,276,277,278]
def s7_7t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,1,1,0,0,10,1,8,4,1,4,1,10,10,1,4,6] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_7 (p : F) (h : p ∉ pts 415) : ∃ t : Fin L8.size, Moves (insert p (pts 415)) (pts L8[t]) := by
  refine ⟨s7_7t p,checkedMove (catalog[s7_7i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 415 p = false → ∀ x : F, bit L8[s7_7t p] ((catalog[s7_7i[p.val]!]!).pt x) = (decide (x=p) || bit 415 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_8i : Array Nat := #[0,0,0,0,0,0,0,279,280,150,195,119,281,282,0,255,0,192,155,283,200]
def s7_8t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,0,8,11,8,8,8,8,8,8,8,0,8,0,8,11,8,8] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_8 (p : F) (h : p ∉ pts 81951) : ∃ t : Fin L8.size, Moves (insert p (pts 81951)) (pts L8[t]) := by
  refine ⟨s7_8t p,checkedMove (catalog[s7_8i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 81951 p = false → ∀ x : F, bit L8[s7_8t p] ((catalog[s7_8i[p.val]!]!).pt x) = (decide (x=p) || bit 81951 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s7_9i : Array Nat := #[0,0,0,0,284,43,203,285,0,61,142,286,287,288,289,0,0,290,291,132,292]
def s7_9t (p : F) : Fin L8.size := ⟨(#[0,0,0,0,6,6,6,6,0,6,6,6,6,6,6,0,0,6,6,6,6] : Array Nat)[p.val]! % 13,Nat.mod_lt _ (by decide)⟩
theorem s7_9 (p : F) (h : p ∉ pts 98575) : ∃ t : Fin L8.size, Moves (insert p (pts 98575)) (pts L8[t]) := by
  refine ⟨s7_9t p,checkedMove (catalog[s7_9i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 98575 p = false → ∀ x : F, bit L8[s7_9t p] ((catalog[s7_9i[p.val]!]!).pt x) = (decide (x=p) || bit 98575 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N8 : NormAt 8 L8 := by
  apply stepNorm N7
  intro r
  change Fin 10 at r
  fin_cases r
  · exact s7_0
  · exact s7_1
  · exact s7_2
  · exact s7_3
  · exact s7_4
  · exact s7_5
  · exact s7_6
  · exact s7_7
  · exact s7_8
  · exact s7_9

end Cached8101.Plane21
