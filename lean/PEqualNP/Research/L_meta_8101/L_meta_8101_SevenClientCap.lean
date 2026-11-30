import PEqualNP.Research.L_meta_8101.L_meta_8101_NineClientCounting
namespace Cached8101
open SixCore (core coreMem)

theorem meetUnionCap (D X : Finset V) (n : ℕ) (cap : ∀ a ∈ X, (near a ∩ D).card ≤ n) :
    (D ∩ X.biUnion near).card ≤ X.card * n := by
  classical
  have sub : D ∩ X.biUnion near ⊆ X.biUnion (fun a => near a ∩ D) := by
    intro q hq
    obtain ⟨qd,h⟩ := Finset.mem_inter.mp hq
    obtain ⟨a,ax,qa⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨a,ax,Finset.mem_inter.mpr ⟨qa,qd⟩⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul X _ n cap)

/-- An eight-point set cannot be minimally obstructed to a two-line cover.
Four collinear points force their line whenever an outside point is omitted.
The other at least four points must then be collinear too. -/
theorem twoLinesAfterDeletion {S : Finset V} (large : 8 ≤ S.card)
    (cap : ∀ a, (near a ∩ S).card ≤ 4)
    (del : ∀ p ∈ S, ∃ X : Finset V, X.card ≤ 2 ∧ S.erase p ⊆ X.biUnion near) :
    ∃ Y : Finset V, Y.card ≤ 2 ∧ S ⊆ Y.biUnion near := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨X,width,covers⟩ := del p hp
  have sub : S.erase p ⊆ S ∩ X.biUnion near :=
    fun q hq => Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hq).2,covers hq⟩
  obtain ⟨a,ac⟩ : ∃ a, 4 ≤ (near a ∩ S).card := by
    by_contra! all
    have b := (Finset.card_le_card sub).trans (meetUnionCap S X 3 (fun a _ => by have := all a; omega))
    have e := Finset.card_erase_add_one hp
    omega
  let R := S \ near a
  have cnt := Finset.card_sdiff_add_card_inter S (near a)
  rw [Finset.inter_comm S] at cnt
  change R.card + _ = _ at cnt
  have four : 4 ≤ R.card := by have := cap a; omega
  have rem {r} (hr : r ∈ R) : ∃ z, R.erase r ⊆ near z := by
    obtain ⟨rs,ra⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨Y,wy,cy⟩ := del r rs
    have ay : a ∈ Y := by
      by_contra out
      have proj : near a ∩ S ⊆ near a ∩ Y.biUnion near := by
        intro q hq
        obtain ⟨qa,qs⟩ := Finset.mem_inter.mp hq
        exact Finset.mem_inter.mpr ⟨qa,cy (Finset.mem_erase.mpr ⟨fun e => ra (e ▸ qa),qs⟩)⟩
      have b := (Finset.card_le_card proj).trans (pencilMeets out)
      omega
    have e := Finset.card_erase_add_one ay
    have one : (Y.erase a).card ≤ 1 := by omega
    have toY : R.erase r ⊆ (Y.erase a).biUnion near := by
      intro q hq
      obtain ⟨qr,hR⟩ := Finset.mem_erase.mp hq
      obtain ⟨qs,qa⟩ := Finset.mem_sdiff.mp hR
      obtain ⟨b,byY,qb⟩ := Finset.mem_biUnion.mp (cy (Finset.mem_erase.mpr ⟨qr,qs⟩))
      exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_erase.mpr ⟨fun eq => qa (eq ▸ qb),byY⟩,qb⟩
    have er := Finset.card_erase_add_one hr
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (R.erase r).card by omega)
    obtain ⟨z,zy,_⟩ := Finset.mem_biUnion.mp (toY hq)
    refine ⟨z,?_⟩
    intro t ht
    obtain ⟨w,wy,tw⟩ := Finset.mem_biUnion.mp (toY ht)
    exact (Finset.card_le_one.mp one w wy z zy) ▸ tw
  obtain ⟨r,hr,t,ht,rt⟩ := Finset.one_lt_card.mp (show 1 < R.card by omega)
  obtain ⟨z,zr⟩ := rem hr
  obtain ⟨w,wt⟩ := rem ht
  have zw : z = w := by
    by_contra ne
    have inc : (R.erase r).erase t ⊆ near z ∩ near w := by
      intro q hq
      obtain ⟨qt,qr⟩ := Finset.mem_erase.mp hq
      exact Finset.mem_inter.mpr ⟨zr qr,wt (Finset.mem_erase.mpr ⟨qt,(Finset.mem_erase.mp qr).2⟩)⟩
    have b := (Finset.card_le_card inc).trans (commonSmall z w ne)
    have e := Finset.card_erase_add_one hr
    have e2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨rt.symm,ht⟩ : t ∈ R.erase r)
    omega
  have rz : r ∈ near z := zw ▸ wt (Finset.mem_erase.mpr ⟨rt,hr⟩)
  refine ⟨{a,z},Finset.card_insert_le _ _ |>.trans (by simp),?_⟩
  intro q qs
  by_cases qa : q ∈ near a
  · exact Finset.mem_biUnion.mpr ⟨a,by simp,qa⟩
  · have qz : q ∈ near z := by
      by_cases eq : q = r
      · exact eq ▸ rz
      · exact zr (Finset.mem_erase.mpr ⟨eq,Finset.mem_sdiff.mpr ⟨qs,qa⟩⟩)
    exact Finset.mem_biUnion.mpr ⟨z,by simp,qz⟩

theorem sevenClientCap (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c w} (wu : w ∈ extraOwners K f (!c))
    (large : 9 ≤ (core K.A K.B c).card) : (coreClients K f c w).card ≤ 7 := by
  classical
  let T := coreClients K f c w
  have tc : T ⊆ core K.A K.B c := Finset.filter_subset _ _
  by_contra! big
  have largeT : 8 ≤ T.card := by change 7 < T.card at big; omega
  have cut (p : V) (pt : p ∈ T) : ∃ Y : Finset V, Y.card ≤ 2 ∧ T.erase p ⊆ Y.biUnion near := by
    have pd := tc pt
    have wp : w ∈ backupsOf K f c p := Finset.mem_filter.mpr ⟨wu,(Finset.mem_filter.mp pt).2⟩
    have e := Finset.card_erase_add_one wp
    have width := actualBackupWidth K ho pd
    obtain ⟨y,hy,opp⟩ := otherOnOwned ho pd
    have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
    obtain ⟨X,hx,_,attends,omits⟩ := usableBackupOwners K ho pref four pd
    let Y := insert y ((backupsOf K f c p).erase w)
    have cap := Finset.card_insert_le y ((backupsOf K f c p).erase w)
    refine ⟨Y,by dsimp only [Y]; omega,?_⟩
    intro q hq
    obtain ⟨qp,qt⟩ := Finset.mem_erase.mp hq
    rcases omits q (Finset.mem_erase.mpr ⟨qp,tc qt⟩) with all | ⟨z,zx,qz,avoid⟩
    · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (all y hy yc).symm⟩
    · have zw : z ≠ w := fun eq => avoid (eq ▸ (Finset.mem_filter.mp qt).2)
      have zp : z ∈ backupsOf K f c p := Finset.mem_filter.mpr ⟨hx zx,attends z zx⟩
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨zw,zp⟩),qz⟩
  obtain ⟨Y,width,sub⟩ := twoLinesAfterDeletion largeT (fun a =>
    (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl tc)).trans
      (corePencilsAtMostFour K ho pref four c a)) cut
  have small := nineArbitraryPair K ho pref four large width
  have inc : T ⊆ core K.A K.B c ∩ Y.biUnion near := fun q hq => Finset.mem_inter.mpr ⟨tc hq,sub hq⟩
  have := (Finset.card_le_card inc).trans small
  omega

end Cached8101
#print axioms Cached8101.sevenClientCap
