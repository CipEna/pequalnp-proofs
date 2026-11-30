import PEqualNP.Research.L_meta_8101.L_meta_8101_TagBackupDestinations
namespace Cached8101.CorePair
open SixCore (core coreMem taggedInCore taggedEquiv)
attribute [local irreducible] core vertices

structure Shape where
  k : Nat
  a : Nat
  b : Nat

def Shape.ex (s : Shape) (d : Bool) := if d then s.b else s.a
def Shape.n (s : Shape) (d : Bool) := s.k + s.ex d
def Shape.u (s : Shape) := s.k-2
def Shape.base (s : Shape) (d : Bool) := s.u + (if d then s.a else 0)
def Shape.allowed (s : Shape) (d : Bool) (r : Nat) := r < s.u ∨
  (s.base (!d) ≤ r ∧ r < s.base (!d) + s.ex (!d))
def shore (c d : Bool) := if d then !c else c
theorem shoreNot (c d) : shore c (!d) = !(shore c d) := by cases d <;> simp [shore]

structure Index (K : Candidate) (f : V → OperandId 20) (c : Bool) (s : Shape) where
  v : Bool → Nat → V
  label : Nat → OperandId 20
  inside : ∀ d p, p < s.n d → v d p ∈ core K.A K.B (shore c d)
  inj : ∀ d p q, p < s.n d → q < s.n d → v d p = v d q → p = q
  pairedVertex : ∀ d p, p < s.k → f (v d p) = f (v (!d) p)
  extra : ∀ d i, i < s.ex d → label (s.base d+i) = f (v d (s.k+i))
  reserved : ∀ d, label (if d then 1 else 0) ∈ pureSigns K f (shore c d)
  unused : ∀ j ∈ unusedSigns f, ∃ r < s.u, label r = j
  dest : ∀ d, ∀ j ∈ unpairedCoreSigns K f (shore c d), ∃ r, s.allowed d r ∧ label r = j

theorem indexOf (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {s : Shape} (hs : 4 ≤ s.k) (count : (paired f).card = s.k)
    (c : Bool) (size : ∀ d, (core K.A K.B (shore c d)).card = s.n d) : Nonempty (Index K f c s) := by
  classical
  let E := (((tagged f c).orderIsoOfFin ((taggedCount ho c).trans count)).toEquiv).trans (taggedEquiv ho c)
  let P (d) := E.trans (taggedEquiv ho (shore c d)).symm
  let W (d) := core K.A K.B (shore c d) \ tagged f (shore c d)
  have nw (d) : (W d).card = s.ex d := by
    dsimp only [W]; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref _),size,taggedCount ho,count]
    unfold Shape.n; omega
  let X (d) := (W d).orderIsoOfFin (nw d)
  let v (d : Bool) (p : Nat) : V := if pt : p < s.k then (P d ⟨p,pt⟩).val else
    if hh : p < s.n d then (X d ⟨p-s.k,by unfold Shape.n at hh; omega⟩).val else 0
  have tag (d p) (pt : p < s.k) : v d p ∈ tagged f (shore c d) := by
    simpa only [v,dite_eq_left pt] using (P d ⟨p,pt⟩).property
  have untag (d p) (pt : ¬p < s.k) (hh : p < s.n d) : v d p ∈ W d := by
    dsimp only [v]; rw [dif_neg pt,dif_pos hh]; exact (X d _).property
  have inside (d p) (hp : p < s.n d) : v d p ∈ core K.A K.B (shore c d) := by
    by_cases pt : p < s.k
    · exact taggedInCore ho pref _ (tag d p pt)
    · exact (Finset.mem_sdiff.mp (untag d p pt hp)).1
  have part (d p) (hp : p < s.k) : f (v d p) = (E ⟨p,hp⟩).val := by
    dsimp only [v]; rw [dif_pos hp]
    exact congrArg Subtype.val ((taggedEquiv ho _).apply_symm_apply _)
  have pick (d) : (pureSigns K f (shore c d)).Nonempty := by
    obtain ⟨j,jh,_⟩ := corePureSign K ho (inside d 0 (by unfold Shape.n; omega))
    exact ⟨j,jh⟩
  obtain ⟨j,jp⟩ := pick false
  obtain ⟨k,kp⟩ := pick true
  have jk : j ≠ k := fun eq => (Finset.mem_sdiff.mp (pureSubsetFree jp)).2 (eq ▸ kp)
  let U := unusedSigns f
  let H := (U.erase j).erase k
  have ju : j ∈ U := (Finset.mem_filter.mp jp).1
  have ku : k ∈ U := (Finset.mem_filter.mp kp).1
  have hu : U.card+2 = (paired f).card := sharedUnusedCount ho
  have hn : H.card = s.u-2 := by
    dsimp only [H]; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨jk.symm,ku⟩),Finset.card_erase_of_mem ju]
    unfold Shape.u; omega
  let HS : Fin (s.u-2) ≃ ↥H := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hn)).symm
  let label (r : Nat) := if rz : r = 0 then j else if ro : r = 1 then k else if h : r < s.u then
    (HS ⟨r-2,by omega⟩).val else if r < s.u+s.a then f (v false (s.k+(r-s.u))) else
    f (v true (s.k+(r-(s.u+s.a))))
  have uu : 2 ≤ s.u := by unfold Shape.u; omega
  have extra (d i) (ih : i < s.ex d) : label (s.base d+i) = f (v d (s.k+i)) := by
    cases d
    · change i < s.a at ih
      change label (s.u+0+i) = _
      simp only [Nat.add_zero,label]
      simp only [show s.u+i ≠ 0 by omega,show s.u+i ≠ 1 by omega,show ¬s.u+i<s.u by omega,
        show s.u+i<s.u+s.a by omega,if_false,dite_false,if_true,Nat.add_sub_cancel_left]
    · change label (s.u+s.a+i) = _
      simp only [label,show s.u+s.a+i ≠ 0 by omega,show s.u+s.a+i ≠ 1 by omega,
        show ¬s.u+s.a+i<s.u by omega,show ¬s.u+s.a+i<s.u+s.a by omega,if_false,dite_false,Nat.add_sub_cancel_left]
  refine ⟨⟨v,label,inside,?_,fun d p hp => (part d p hp).trans (part (!d) p hp).symm,extra,?_,?_,?_⟩⟩
  · intro d p q hp hq eq
    by_cases pt : p < s.k <;> by_cases qt : q < s.k
    · have a := (P d).injective (Subtype.ext (by simpa only [v,dif_pos pt,dif_pos qt] using eq))
      exact congrArg Fin.val a
    · exact ((Finset.mem_sdiff.mp (untag d q qt hq)).2 (eq ▸ tag d p pt)).elim
    · exact ((Finset.mem_sdiff.mp (untag d p pt hp)).2 (eq.symm ▸ tag d q qt)).elim
    · have a := (X d).injective (Subtype.ext (by simpa only [v,dif_neg pt,dif_neg qt,dif_pos hp,dif_pos hq] using eq))
      have b := congrArg Fin.val a
      change p-s.k=q-s.k at b; omega
  · intro d; cases d
    · exact jp
    · exact kp
  · intro t tu
    by_cases tj : t = j
    · exact ⟨0,by omega,tj.symm⟩
    by_cases tk : t = k
    · exact ⟨1,by omega,tk.symm⟩
    let a := HS.symm ⟨t,Finset.mem_erase.mpr ⟨tk,Finset.mem_erase.mpr ⟨tj,tu⟩⟩⟩
    have al := a.isLt
    have lt : a.val+2 < s.u := by omega
    refine ⟨a.val+2,lt,?_⟩
    simp only [label,show a.val+2 ≠ 0 by omega,show a.val+2 ≠ 1 by omega,if_false,dite_false,dite_eq_left lt]
    exact congrArg Subtype.val (HS.apply_symm_apply _)
  · intro d t th
    obtain ⟨w,ww,rfl⟩ := Finset.mem_image.mp th
    have wx : w ∈ W (!d) := by simpa only [W,shoreNot] using ww
    let a := (X (!d)).symm ⟨w,wx⟩
    have ai := a.isLt
    have vs : v (!d) (s.k+a.val) = w := by
      change (if pt : _ then _ else if hh : _ then _ else _) = _
      rw [dif_neg (by omega),dif_pos (by unfold Shape.n; omega)]
      have ix : (⟨s.k+a.val-s.k,by omega⟩ : Fin (s.ex (!d))) = a := Fin.ext (show s.k+a.val-s.k = a.val by omega)
      rw [ix]
      exact congrArg Subtype.val ((X (!d)).apply_symm_apply _)
    exact ⟨s.base (!d)+a.val,.inr ⟨by omega,by omega⟩,(extra (!d) _ ai).trans (congrArg f vs)⟩
end Cached8101.CorePair
#print axioms Cached8101.CorePair.indexOf

