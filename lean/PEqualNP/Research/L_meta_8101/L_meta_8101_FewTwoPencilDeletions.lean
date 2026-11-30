import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSecant
namespace Cached8101.Restricted

theorem fewTwoPencilDeletions {D T : Finset V} (size : 7 ≤ D.card) (sub : T ⊆ D)
    (cap : ∀ a, (near a ∩ D).card ≤ 3) (del : ∀ p ∈ T, PencilCover (D.erase p) 2) : T.card ≤ 3 := by
  classical
  by_contra! tags
  have line {a p} (wide : 3 ≤ (near a ∩ D).card) (out : p ∈ T \ near a) :
      ∃ b, b ≠ a ∧ ((D \ near a).erase p) ⊆ near b := by
    obtain ⟨pt,pa⟩ := Finset.mem_sdiff.mp out
    obtain ⟨X,w,cov⟩ := del p pt
    have af : a ∈ X := by
      by_contra miss
      have inc : near a ∩ D ⊆ near a ∩ X.biUnion near := by
        intro q hq
        obtain ⟨qa,qd⟩ := Finset.mem_inter.mp hq
        exact Finset.mem_inter.mpr ⟨qa,cov (Finset.mem_erase.mpr ⟨fun e => pa (e ▸ qa),qd⟩)⟩
      have le := (Finset.card_le_card inc).trans (pencilMeets miss)
      omega
    have sz := Finset.card_erase_add_one af
    let S := (D \ near a).erase p
    have count := Finset.card_sdiff_add_card_inter D (near a)
    rw [Finset.inter_comm D] at count
    have wt := cap a
    have e := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨sub pt,pa⟩ : p ∈ D \ near a)
    have take : S ⊆ (X.erase a).biUnion near := by
      intro q hq
      obtain ⟨qp,qq⟩ := Finset.mem_erase.mp hq
      obtain ⟨qd,qa⟩ := Finset.mem_sdiff.mp qq
      obtain ⟨b,bx,qb⟩ := Finset.mem_biUnion.mp (cov (Finset.mem_erase.mpr ⟨qp,qd⟩))
      exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_erase.mpr ⟨fun eq => qa (eq ▸ qb),bx⟩,qb⟩
    obtain ⟨q,qs⟩ := Finset.card_pos.mp (show 0 < S.card by dsimp only [S]; omega)
    obtain ⟨b,bx,_⟩ := Finset.mem_biUnion.mp (take qs)
    refine ⟨b,(Finset.mem_erase.mp bx).1,?_⟩
    intro u us
    obtain ⟨t,tx,ut⟩ := Finset.mem_biUnion.mp (take us)
    exact (Finset.card_le_one.mp (show (X.erase a).card ≤ 1 by omega) t tx b bx) ▸ ut
  have outside {a} (wide : 3 ≤ (near a ∩ D).card) : (T \ near a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra pq
    let R := D \ near a
    have sz := Finset.card_sdiff_add_card_inter D (near a)
    rw [Finset.inter_comm D] at sz
    have sizeR : 4 ≤ R.card := by have := cap a; dsimp only [R]; omega
    obtain ⟨u,_,pu⟩ := line wide hp
    obtain ⟨v,_,qv⟩ := line wide hq
    have rp : p ∈ R := Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩
    have rq : q ∈ R.erase p := Finset.mem_erase.mpr ⟨Ne.symm pq,Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp hq).1,(Finset.mem_sdiff.mp hq).2⟩⟩
    have uv : u = v := by
      by_contra diff
      have inc : (R.erase p).erase q ⊆ near u ∩ near v := by
        intro t ht
        obtain ⟨tq,tr⟩ := Finset.mem_erase.mp ht
        exact Finset.mem_inter.mpr ⟨pu tr,qv (Finset.mem_erase.mpr ⟨tq,(Finset.mem_erase.mp tr).2⟩)⟩
      have le := (Finset.card_le_card inc).trans (commonSmall u v diff)
      have a := Finset.card_erase_add_one rp
      have b := Finset.card_erase_add_one rq
      omega
    have inc : R ⊆ near u ∩ D := by
      intro t ht
      refine Finset.mem_inter.mpr ⟨?_,(Finset.mem_sdiff.mp ht).1⟩
      by_cases eq : t = p
      · exact uv ▸ qv (Finset.mem_erase.mpr ⟨eq ▸ pq,ht⟩)
      · exact pu (Finset.mem_erase.mpr ⟨eq,ht⟩)
    have le := (Finset.card_le_card inc).trans (cap u)
    omega
  obtain ⟨r,rt⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨X,wx,cov⟩ := del r rt
  obtain ⟨a,wide⟩ : ∃ a, 3 ≤ (near a ∩ D).card := by
    by_contra! small
    have sub' : D.erase r ⊆ D ∩ X.biUnion near := fun t ht => Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp ht).2,cov ht⟩
    have le := (Finset.card_le_card sub').trans (meetUnionCap D X 2 (fun a _ => by have := small a; omega))
    have er := Finset.card_erase_add_one (sub rt)
    omega
  have toa := Finset.card_sdiff_add_card_inter T (near a)
  have ix : (T ∩ near a).card ≤ 3 := (Finset.card_le_card (Finset.inter_subset_inter sub Finset.Subset.rfl)).trans (by rw [Finset.inter_comm D]; exact cap a)
  obtain ⟨p,pt⟩ := Finset.card_pos.mp (show 0 < (T \ near a).card by omega)
  obtain ⟨b,ba,hb⟩ := line wide pt
  have cb := Finset.card_sdiff_add_card_inter D (near a)
  rw [Finset.inter_comm D] at cb
  have e := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp pt).1,(Finset.mem_sdiff.mp pt).2⟩ : p ∈ D \ near a)
  have inc : (D \ near a).erase p ⊆ near b ∩ D := fun z hz => Finset.mem_inter.mpr ⟨hb hz,(Finset.mem_sdiff.mp (Finset.mem_erase.mp hz).2).1⟩
  have bw : 3 ≤ (near b ∩ D).card := by have := Finset.card_le_card inc; have := cap a; omega
  have oa := outside wide
  have ob := outside bw
  have tt : T ⊆ ((T \ near a) ∪ (T \ near b)) ∪ (near b ∩ near a) := by
    intro z zt
    by_cases za : z ∈ near a
    · by_cases zb : z ∈ near b
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨zb,za⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨zt,zb⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨zt,za⟩))
  have le := (Finset.card_le_card tt).trans (Finset.card_union_le _ _)
  have union := Finset.card_union_le (T \ near a) (T \ near b)
  have meet := commonSmall b a ba
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.fewTwoPencilDeletions

