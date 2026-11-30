import PEqualNP.Research.L_meta_8101.L_meta_8101_NineMixedCenter
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

/-- An eight-point set meeting each line at most four times, and each
two-line union at most seven times, has at most one deletion admitting a
two-line cover. This also permits deletion indices outside the set. -/
theorem eightUniqueDeletion {D T : Finset V} (large : 8 ≤ D.card)
    (cap : ∀ a, (near a ∩ D).card ≤ 4) (pair : ∀ X : Finset V, X.card ≤ 2 → (D ∩ X.biUnion near).card ≤ 7)
    (deletions : ∀ p ∈ T, PencilCover (D.erase p) 2) : T.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p pt q qt
  by_contra pq
  obtain ⟨X,wx,cover⟩ := deletions p pt
  have sub : D.erase p ⊆ D ∩ X.biUnion near := fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2,cover hx⟩
  obtain ⟨a,wide⟩ : ∃ a, 4 ≤ (near a ∩ D).card := by
    by_contra! no
    have le := (Finset.card_le_card sub).trans (meetUnionCap D X 3 (fun a _ => by have := no a; omega))
    rw [Finset.card_erase_eq_ite] at le
    split at le <;> omega
  let R := D \ near a
  have cnt := Finset.card_sdiff_add_card_inter D (near a)
  rw [Finset.inter_comm D] at cnt
  have four : 4 ≤ R.card := by have := cap a; change _ ≤ (D \ near a).card; omega
  have other (r) (rt : r ∈ T) : ∃ b, R.erase r ⊆ near b := by
    obtain ⟨Y,wy,hY⟩ := deletions r rt
    have ay : a ∈ Y := by
      by_contra miss
      have sub : (near a ∩ D).erase r ⊆ near a ∩ Y.biUnion near := by
        intro x hx
        obtain ⟨xr,xx⟩ := Finset.mem_erase.mp hx
        obtain ⟨xa,xd⟩ := Finset.mem_inter.mp xx
        exact Finset.mem_inter.mpr ⟨xa,hY (Finset.mem_erase.mpr ⟨xr,xd⟩)⟩
      have b := (Finset.card_le_card sub).trans (pencilMeets miss)
      rw [Finset.card_erase_eq_ite] at b
      split at b <;> omega
    have rest : R.erase r ⊆ (Y.erase a).biUnion near := by
      intro x hx
      obtain ⟨xr,xx⟩ := Finset.mem_erase.mp hx
      obtain ⟨xd,xa⟩ := Finset.mem_sdiff.mp xx
      obtain ⟨b,by',xb⟩ := Finset.mem_biUnion.mp (hY (Finset.mem_erase.mpr ⟨xr,xd⟩))
      exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_erase.mpr ⟨fun e => xa (e ▸ xb),by'⟩,xb⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (R.erase r).card by rw [Finset.card_erase_eq_ite]; split <;> omega)
    obtain ⟨b,hb,_⟩ := Finset.mem_biUnion.mp (rest hx)
    have z := Finset.card_erase_add_one ay
    refine ⟨b,?_⟩
    intro t ht
    obtain ⟨l,hl,tl⟩ := Finset.mem_biUnion.mp (rest ht)
    exact (Finset.card_le_one.mp (show (Y.erase a).card ≤ 1 by omega) l hl b hb) ▸ tl
  obtain ⟨b,lb⟩ := other p pt
  obtain ⟨l,ll⟩ := other q qt
  have bl : b = l := by
    by_contra diff
    have sub : (R.erase p).erase q ⊆ near b ∩ near l := by
      intro t ht
      obtain ⟨tq,tp⟩ := Finset.mem_erase.mp ht
      exact Finset.mem_inter.mpr ⟨lb tp,ll (Finset.mem_erase.mpr ⟨tq,(Finset.mem_erase.mp tp).2⟩)⟩
    have le := (Finset.card_le_card sub).trans (commonSmall b l diff)
    rw [Finset.card_erase_eq_ite,Finset.card_erase_eq_ite] at le
    split at le <;> split at le <;> omega
  have incl : D ⊆ D ∩ ({a,b} : Finset V).biUnion near := by
    intro t td
    refine Finset.mem_inter.mpr ⟨td,?_⟩
    by_cases ta : t ∈ near a
    · exact Finset.mem_biUnion.mpr ⟨a,by simp,ta⟩
    have tr : t ∈ R := Finset.mem_sdiff.mpr ⟨td,ta⟩
    refine Finset.mem_biUnion.mpr ⟨b,by simp,?_⟩
    by_cases e : t = p
    · exact bl ▸ ll (Finset.mem_erase.mpr ⟨e ▸ pq,tr⟩)
    · exact lb (Finset.mem_erase.mpr ⟨e,tr⟩)
  have le := (Finset.card_le_card incl).trans (pair {a,b} (by have := Finset.card_insert_le a ({b} : Finset V); simpa using this))
  omega

theorem sparseRowsAtEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c D T}
    (clean : Clean K f c D) (eight : 8 ≤ D.card) (sub : T ⊆ core K.A K.B c)
    (rows : ∀ p ∈ T, Row K f c D p) (thin : ∀ p ∈ T, (backupsOf K f c p).card ≤ 1) : T.card ≤ 1 := by
  classical
  apply eightUniqueDeletion eight (corePencilsAtMostFour K ho pref c clean.sub clean.rows clean.tags)
    (fun _ => eightArbitraryPair K ho pref clean.sub clean.rows clean.tags eight)
  intro p pt
  obtain ⟨X,xu,_,att,uses⟩ := rows p pt
  obtain ⟨y,hy,oy⟩ := otherOnOwned ho (sub pt)
  have b := (Finset.card_le_card (show X ⊆ backupsOf K f c p from fun a ha => Finset.mem_filter.mpr ⟨xu ha,att a ha⟩)).trans (thin p pt)
  refine ⟨insert y X,(Finset.card_insert_le y X).trans (by omega),?_⟩
  intro q hq
  rcases uses q hq with own|⟨a,ax,qa,_⟩
  · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (own y hy (boolOpposite (Ne.symm oy))).symm⟩
  · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_of_mem ax,qa⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sparseRowsAtEight

