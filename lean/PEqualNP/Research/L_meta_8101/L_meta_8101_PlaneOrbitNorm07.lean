import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm06
namespace Cached8101.Plane21
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
def L7 : Array Nat := #[127,319,4159,16447,223,16479,65631,415,81951,98575]
def s6_0i : Array Nat := #[0,0,0,0,0,0,0,161,0,162,163,164,0,165,0,166,167,168,169,166,65]
def s6_0t (p : F) : Fin L7.size := ⟨(#[0,0,0,0,0,0,0,0,1,1,0,0,2,0,3,3,3,3,0,0,0] : Array Nat)[p.val]! % 10,Nat.mod_lt _ (by decide)⟩
theorem s6_0 (p : F) (h : p ∉ pts 63) : ∃ t : Fin L7.size, Moves (insert p (pts 63)) (pts L7[t]) := by
  refine ⟨s6_0t p,checkedMove (catalog[s6_0i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 63 p = false → ∀ x : F, bit L7[s6_0t p] ((catalog[s6_0i[p.val]!]!).pt x) = (decide (x=p) || bit 63 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s6_1i : Array Nat := #[0,0,0,0,0,0,0,0,170,81,68,81,171,172,0,68,0,173,174,175,176]
def s6_1t (p : F) : Fin L7.size := ⟨(#[0,0,0,0,0,0,0,4,0,4,0,0,0,0,5,4,6,0,5,0,0] : Array Nat)[p.val]! % 10,Nat.mod_lt _ (by decide)⟩
theorem s6_1 (p : F) (h : p ∉ pts 95) : ∃ t : Fin L7.size, Moves (insert p (pts 95)) (pts L7[t]) := by
  refine ⟨s6_1t p,checkedMove (catalog[s6_1i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 95 p = false → ∀ x : F, bit L7[s6_1t p] ((catalog[s6_1i[p.val]!]!).pt x) = (decide (x=p) || bit 95 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s6_2i : Array Nat := #[0,0,0,0,0,161,0,0,0,177,118,178,179,180,181,182,183,123,184,185,65]
def s6_2t (p : F) : Fin L7.size := ⟨(#[0,0,0,0,0,0,4,0,7,4,1,3,0,1,3,4,7,7,0,3,1] : Array Nat)[p.val]! % 10,Nat.mod_lt _ (by decide)⟩
theorem s6_2 (p : F) (h : p ∉ pts 159) : ∃ t : Fin L7.size, Moves (insert p (pts 159)) (pts L7[t]) := by
  refine ⟨s6_2t p,checkedMove (catalog[s6_2i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 159 p = false → ∀ x : F, bit L7[s6_2t p] ((catalog[s6_2i[p.val]!]!).pt x) = (decide (x=p) || bit 159 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s6_3i : Array Nat := #[0,0,0,0,0,0,0,181,186,187,188,189,190,87,0,191,0,192,155,116,123]
def s6_3t (p : F) : Fin L7.size := ⟨(#[0,0,0,0,0,3,5,3,3,3,3,3,3,3,0,3,8,3,5,3,3] : Array Nat)[p.val]! % 10,Nat.mod_lt _ (by decide)⟩
theorem s6_3 (p : F) (h : p ∉ pts 16415) : ∃ t : Fin L7.size, Moves (insert p (pts 16415)) (pts L7[t]) := by
  refine ⟨s6_3t p,checkedMove (catalog[s6_3i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 16415 p = false → ∀ x : F, bit L7[s6_3t p] ((catalog[s6_3i[p.val]!]!).pt x) = (decide (x=p) || bit 16415 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s6_4i : Array Nat := #[0,0,0,0,0,167,0,183,193,194,195,119,196,197,0,122,0,198,124,199,200]
def s6_4t (p : F) : Fin L7.size := ⟨(#[0,0,0,0,0,3,6,7,7,7,3,3,3,7,8,7,0,7,6,3,3] : Array Nat)[p.val]! % 10,Nat.mod_lt _ (by decide)⟩
theorem s6_4 (p : F) (h : p ∉ pts 65567) : ∃ t : Fin L7.size, Moves (insert p (pts 65567)) (pts L7[t]) := by
  refine ⟨s6_4t p,checkedMove (catalog[s6_4i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 65567 p = false → ∀ x : F, bit L7[s6_4t p] ((catalog[s6_4i[p.val]!]!).pt x) = (decide (x=p) || bit 65567 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s6_5i : Array Nat := #[0,0,0,0,201,202,203,204,0,205,206,207,208,209,210,0,0,211,212,213,214]
def s6_5t (p : F) : Fin L7.size := ⟨(#[0,0,0,0,1,7,1,7,0,7,1,7,7,7,1,0,9,7,1,1,7] : Array Nat)[p.val]! % 10,Nat.mod_lt _ (by decide)⟩
theorem s6_5 (p : F) (h : p ∉ pts 33039) : ∃ t : Fin L7.size, Moves (insert p (pts 33039)) (pts L7[t]) := by
  refine ⟨s6_5t p,checkedMove (catalog[s6_5i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 33039 p = false → ∀ x : F, bit L7[s6_5t p] ((catalog[s6_5i[p.val]!]!).pt x) = (decide (x=p) || bit 33039 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s6_6i : Array Nat := #[0,0,0,0,215,216,135,217,132,218,0,138,219,220,221,49,222,223,145,0,224]
def s6_6t (p : F) : Fin L7.size := ⟨(#[0,0,0,0,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,0,2] : Array Nat)[p.val]! % 10,Nat.mod_lt _ (by decide)⟩
theorem s6_6 (p : F) (h : p ∉ pts 525327) : ∃ t : Fin L7.size, Moves (insert p (pts 525327)) (pts L7[t]) := by
  refine ⟨s6_6t p,checkedMove (catalog[s6_6i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 525327 p = false → ∀ x : F, bit L7[s6_6t p] ((catalog[s6_6i[p.val]!]!).pt x) = (decide (x=p) || bit 525327 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
def s6_7i : Array Nat := #[0,0,0,0,0,225,60,148,226,227,151,228,59,229,0,33,0,154,155,230,160]
def s6_7t (p : F) : Fin L7.size := ⟨(#[0,0,0,8,0,8,8,8,8,8,8,8,8,8,0,8,0,8,8,8,8] : Array Nat)[p.val]! % 10,Nat.mod_lt _ (by decide)⟩
theorem s6_7 (p : F) (h : p ∉ pts 81943) : ∃ t : Fin L7.size, Moves (insert p (pts 81943)) (pts L7[t]) := by
  refine ⟨s6_7t p,checkedMove (catalog[s6_7i[p.val]!]!) ?_⟩
  exact (by decide : ∀ p : F, bit 81943 p = false → ∀ x : F, bit L7[s6_7t p] ((catalog[s6_7i[p.val]!]!).pt x) = (decide (x=p) || bit 81943 x)) p (Bool.eq_false_iff.mpr (fun y => h (memPts.mpr y)))
theorem N7 : NormAt 7 L7 := by
  apply stepNorm N6
  intro r
  change Fin 8 at r
  fin_cases r
  · exact s6_0
  · exact s6_1
  · exact s6_2
  · exact s6_3
  · exact s6_4
  · exact s6_5
  · exact s6_6
  · exact s6_7

end Cached8101.Plane21
