import PEqualNP.Research.L_meta_8101.L_meta_8101_CleanOppositeSupply
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

structure Frame (K : Candidate) (f : V → OperandId 20) (c : Bool) (j h : OperandId 20) : Prop where
  jp : j ∈ pureSigns K f c
  hu : h ∈ unusedSigns f
  diff : j ≠ h
  free : ∀ s ∈ freeFor K f c, s = j ∨ s = h

theorem frames (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) :
    ∃ j k h, Frame K f c j h ∧ Frame K f (!c) k h := by
  classical
  obtain ⟨j,jp⟩ := pureNonempty K ho pref five c
  obtain ⟨k,kp⟩ := pureNonempty K ho pref five (!c)
  let U := unusedSigns f
  have ju : j ∈ U := (Finset.mem_filter.mp jp).1
  have ku : k ∈ U := (Finset.mem_filter.mp kp).1
  have jk : j ≠ k := fun e => (Finset.mem_sdiff.mp (pureSubsetFree jp)).2 (e ▸ kp)
  have card : U.card + 2 = (paired f).card := sharedUnusedCount ho
  have e1 := Finset.card_erase_add_one ku
  have j' := Finset.mem_erase.mpr ⟨jk,ju⟩
  have e2 := Finset.card_erase_add_one (j' : j ∈ U.erase k)
  obtain ⟨h,sole⟩ := Finset.card_eq_one.mp (show ((U.erase k).erase j).card = 1 by omega)
  have inH : h ∈ (U.erase k).erase j := sole ▸ Finset.mem_singleton_self h
  obtain ⟨hj,hu'⟩ := Finset.mem_erase.mp inH
  obtain ⟨hk,hu⟩ := Finset.mem_erase.mp hu'
  have all (s) (su : s ∈ U) : s = j ∨ s = k ∨ s = h := by
    by_cases e : s = j
    · exact .inl e
    by_cases z : s = k
    · exact .inr (.inl z)
    exact .inr (.inr (Finset.mem_singleton.mp (sole ▸ Finset.mem_erase.mpr ⟨e,Finset.mem_erase.mpr ⟨z,su⟩⟩)))
  refine ⟨j,k,h,⟨jp,hu,hj.symm,?_⟩,⟨kp,hu,hk.symm,?_⟩⟩
  · intro s sf
    obtain ⟨su,no⟩ := Finset.mem_sdiff.mp sf
    rcases all s su with eq|eq|eq
    · exact .inl eq
    · exact (no (eq ▸ kp)).elim
    · exact .inr eq
  · intro s sf
    obtain ⟨su,no⟩ := Finset.mem_sdiff.mp sf
    simp only [Bool.not_not] at no
    rcases all s su with eq|eq|eq
    · exact (no (eq ▸ jp)).elim
    · exact .inl eq
    · exact .inr eq

theorem broadOf (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c j h} (fr : Frame K f c j h)
    (no : ∀ p ∈ core K.A K.B c, h ∈ pureSigns K f c → p ∉ vertices K.A K.B h) :
    Broad K f c j h := by
  refine ⟨?_,(Finset.mem_filter.mp fr.jp).1,fr.hu,fr.diff,fr.free⟩
  intro p pd
  obtain ⟨s,sp,sf,hit⟩ := corePureSign K ho pd
  rcases fr.free s sf with eq|eq
  · exact eq ▸ (Finset.mem_inter.mp hit).1
  · exact (no p pd (eq ▸ sp) (eq ▸ (Finset.mem_inter.mp hit).1)).elim

theorem fullOmissionOfDisjoint (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c j h} (fr : Frame K f c j h) (sep : Disjoint (core K.A K.B c) (vertices K.A K.B h)) :
    Split.Omissions K f c := by
  have no := Finset.disjoint_left.mp sep
  have broad := broadOf K ho fr (fun _ hp _ => no hp)
  exact fun p pd => outsideRows K ho pref broad Finset.Subset.rfl pd (no pd)

theorem broadOfMixed (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c j h} (fr : Frame K f c j h)
    (mixed : (sector K (!c) h).Nonempty) : Broad K f c j h := by
  obtain ⟨y,hy⟩ := mixed
  apply broadOf K ho fr
  intro _ _ pure
  have hc := mem_sameColor.mp ((Finset.mem_filter.mp pure).2.2 (Finset.mem_inter.mp hy).1)
  exact (negFlip c ((mem_sameColor.mp (Finset.mem_inter.mp hy).2).symm.trans hc)).elim

end Cached8101.Restricted
#print axioms Cached8101.Restricted.frames
