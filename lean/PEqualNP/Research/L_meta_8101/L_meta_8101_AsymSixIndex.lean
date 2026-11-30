import PEqualNP.Research.L_meta_8101.L_meta_8101_TagBackupDestinations
namespace Cached8101.AsymSix
open SixCore (core coreMem taggedInCore taggedEquiv)
attribute [local irreducible] core vertices

def count (e : Nat) (d : Bool) := if d then 6 else 6+e
def lanes (e : Nat) (d : Bool) := if d then 4+e else 4
def shore (c d : Bool) := if d then !c else c
theorem shoreNot (c d) : shore c (!d) = !(shore c d) := by cases d <;> simp [shore]

structure Index (K : Candidate) (f : V → OperandId 20) (c : Bool) (e : Nat) where
  v : Bool → Nat → V
  label : Nat → OperandId 20
  inside : ∀ d p, p < count e d → v d p ∈ core K.A K.B (shore c d)
  inj : ∀ d p q, p < count e d → q < count e d → v d p = v d q → p = q
  pairedVertex : ∀ d p, p < 6 → f (v d p) = f (v (!d) p)
  largeExtra : ∀ p, p < e → label (4+p) = f (v false (6+p))
  reserved : ∀ d, label (if d then 1 else 0) ∈ pureSigns K f (shore c d)
  unused : ∀ s ∈ unusedSigns f, ∃ r < 4, label r = s
  destinations : ∀ d, ∀ s ∈ unpairedCoreSigns K f (shore c d), ∃ r < lanes e d, label r = s

set_option maxHeartbeats 650000 in
theorem indexOf (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card = 6)
    {c e} (large : (core K.A K.B c).card = 6+e) (small : (core K.A K.B (!c)).card = 6) :
    Nonempty (Index K f c e) := by
  classical
  let E := (((tagged f c).orderIsoOfFin ((taggedCount ho c).trans six)).toEquiv).trans (taggedEquiv ho c)
  let a (d) := E.trans (taggedEquiv ho (shore c d)).symm
  let points (d : Bool) (i : Fin 6) : V := (a d i).val
  have tg d i : points d i ∈ tagged f (shore c d) := (a d i).property
  have pair d i : f (points d i) = (E i).val := congrArg Subtype.val ((taggedEquiv ho (shore c d)).apply_symm_apply (E i))
  let W := core K.A K.B c \ tagged f c
  have nW : W.card = e := by
    have d := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
    change W.card + _ = _ at d
    have tc := (taggedCount ho c).trans six
    omega
  let ext := W.orderIsoOfFin nW
  let v (d : Bool) (p : Nat) : V := if hp : p < 6 then points d ⟨p,hp⟩ else
    if he : p < 6+e then (ext ⟨p-6,by omega⟩).val else 0
  have tag {d p} (h : p < 6) : v d p ∈ tagged f (shore c d) := by simpa only [v,dite_eq_left h] using tg d ⟨p,h⟩
  have inside (d p) (hp : p < count e d) : v d p ∈ core K.A K.B (shore c d) := by
    by_cases pt : p < 6
    · exact taggedInCore ho pref _ (tag pt)
    · cases d
      · change p < 6+e at hp
        dsimp only [v]; rw [dif_neg pt,dif_pos hp]
        exact (Finset.mem_sdiff.mp (ext _).property).1
      · exact (pt hp).elim
  have pure (d) : (pureSigns K f (shore c d)).Nonempty := by
    obtain ⟨j,jp,_⟩ := corePureSign K ho (inside d 0 (by cases d <;> simp [count]))
    exact ⟨j,jp⟩
  obtain ⟨j,jp⟩ := pure false
  obtain ⟨k,kp⟩ := pure true
  have jk : j ≠ k := fun h => (Finset.mem_sdiff.mp (pureSubsetFree jp)).2 (h ▸ kp)
  let U := unusedSigns f
  have ju : j ∈ U := (Finset.mem_filter.mp jp).1
  have ku : k ∈ U := (Finset.mem_filter.mp kp).1
  have after : k ∈ U.erase j := Finset.mem_erase.mpr ⟨Ne.symm jk,ku⟩
  have n : U.card + 2 = (paired f).card := sharedUnusedCount ho
  have e1 := Finset.card_erase_add_one ju
  have e2 := Finset.card_erase_add_one after
  obtain ⟨u,z,_,rest⟩ := Finset.card_eq_two.mp (show ((U.erase j).erase k).card = 2 by omega)
  let label (r : Nat) := match r with
    | 0 => j
    | 1 => k
    | 2 => u
    | 3 => z
    | n+4 => f (v false (6+n))
  refine ⟨⟨v,label,inside,?_,?_,?_,?_,?_,?_⟩⟩
  · intro d p q hp hq eq
    have pe : p < 6+e := by cases d <;> simp only [count, Bool.false_eq_true, ↓reduceIte] at hp hq <;> omega
    have qe : q < 6+e := by cases d <;> simp only [count, Bool.false_eq_true, ↓reduceIte] at hp hq <;> omega
    by_cases pt : p < 6 <;> by_cases qt : q < 6
    · have ve := (a d).injective (Subtype.ext (by simpa only [v,dif_pos pt,dif_pos qt,points] using eq))
      exact congrArg Fin.val ve
    · cases d
      · have out := (Finset.mem_sdiff.mp (ext (⟨q-6,by omega⟩ : Fin e)).property).2
        apply (out ?_).elim
        have t := eq ▸ (tag (d := false) pt)
        simpa only [v,dif_neg qt,dif_pos qe,shore,Bool.false_eq_true,↓reduceIte] using t
      · exact (qt hq).elim
    · cases d
      · have out := (Finset.mem_sdiff.mp (ext (⟨p-6,by omega⟩ : Fin e)).property).2
        apply (out ?_).elim
        have t := eq.symm ▸ (tag (d := false) qt)
        simpa only [v,dif_neg pt,dif_pos pe,shore,Bool.false_eq_true,↓reduceIte] using t
      · exact (pt hp).elim
    · have ve := ext.injective (Subtype.ext (by simpa only [v,dif_neg pt,dif_neg qt,dif_pos pe,dif_pos qe] using eq))
      have h := congrArg Fin.val ve
      change p-6=q-6 at h; omega
  · intro d p hp
    simp only [v,dif_pos hp]
    exact (pair d _).trans (pair (!d) _).symm
  · intro p _
    rw [Nat.add_comm 4 p]
  · intro d
    cases d
    · exact jp
    · exact kp
  · intro s su
    by_cases sj : s = j
    · exact ⟨0,by decide,sj.symm⟩
    by_cases sk : s = k
    · exact ⟨1,by decide,sk.symm⟩
    have hit : s ∈ ({u,z} : Finset _) := rest ▸ Finset.mem_erase.mpr ⟨sk,Finset.mem_erase.mpr ⟨sj,su⟩⟩
    rcases Finset.mem_insert.mp hit with eq|eq
    · exact ⟨2,by decide,eq.symm⟩
    · exact ⟨3,by decide,(Finset.mem_singleton.mp eq).symm⟩
  · intro d s hs
    obtain ⟨w,ww,rfl⟩ := Finset.mem_image.mp hs
    cases d
    · have full : core K.A K.B (!c) = tagged f (!c) := (Finset.eq_of_subset_of_card_le (taggedInCore ho pref (!c))
        (by rw [taggedCount ho (!c),six,small])).symm
      exact ((Finset.mem_sdiff.mp ww).2 (full ▸ (Finset.mem_sdiff.mp ww).1)).elim
    · change w ∈ core K.A K.B (!(!c)) \ tagged f (!(!c)) at ww
      simp only [Bool.not_not] at ww
      let i := ext.symm ⟨w,ww⟩
      have wv : v false (6+i.val) = w := by
        dsimp only [v]
        rw [dif_neg (by omega),dif_pos (by have := i.isLt; omega)]
        have ix : (⟨6+i.val-6,by have := i.isLt; omega⟩ : Fin e) = i := Fin.ext (show 6+i.val-6 = i.val by omega)
        rw [ix]
        exact congrArg Subtype.val (ext.apply_symm_apply _)
      refine ⟨i.val+4,by change _ < 4+e; have := i.isLt; omega,?_⟩
      exact congrArg f wv
end Cached8101.AsymSix
#print axioms Cached8101.AsymSix.indexOf

