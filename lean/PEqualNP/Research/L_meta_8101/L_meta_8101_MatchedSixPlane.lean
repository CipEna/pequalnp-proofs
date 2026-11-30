import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedSixIndex
namespace Cached8101.M6
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices
set_option maxHeartbeats 600000 in
theorem fromPlane (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (ix : Index K f) :
    ∃ m : Model, Rules m := by
  classical
  let v := ix.v
  let j := ix.label
  let C := core K.A K.B
  let sec (d r) := sector K d (j r)
  let mem (d p r) := v d p ∈ vertices K.A K.B (j r)
  let pure (d p r) := mem d p r ∧ vertices K.A K.B (j r) ⊆ sameColor d
  let loc (d p r) := v d p ∈ sec d r ∧ v (!d) p ∉ vertices K.A K.B (j r) ∧ (sec d r).erase (v d p) ⊆ near (v (!d) p)
  let closed (d r) := sec d r ⊆ C d
  let m : Model := ⟨fun p q => plane.Adj (v false p) (v true q),mem,pure,loc,closed⟩
  have geo (d p q) : adj m d p q ↔ plane.Adj (v d p) (v (!d) q) := by cases d; rfl; exact ⟨fun a => a.symm,fun a => a.symm⟩
  have ins (d p) : v d p ∈ C d := taggedInCore ho pref d (ix.tag d p)
  have col (d p) : color (v d p) = d := (coreMem.mp (ins d p)).1
  have dest {p s} (ps : p ∈ vertices K.A K.B s) (nf : s ≠ f p) : ∃ r, j r = s :=
    ix.allLabels s (allTaggedDestination K ho pref ix.allTagged ps nf)
  have sep {d r} (pur : vertices K.A K.B (j r) ⊆ sameColor d) (x) : ¬mem (!d) x r := fun h => negFlip d ((col (!d) x).symm.trans (mem_sameColor.mp (pur h)))
  have shut {d r} (pur : vertices K.A K.B (j r) ⊆ sameColor d) : closed (!d) r := by
    intro x xs
    obtain ⟨xj,xc⟩ := Finset.mem_inter.mp xs
    exact (negFlip d ((mem_sameColor.mp xc).symm.trans (mem_sameColor.mp (pur xj)))).elim
  refine ⟨m,?_⟩
  constructor
  · intro p q x y pq xy
    by_contra! bad
    obtain ⟨px,py,qx,qy⟩ := bad
    exact (ix.inj true).ne xy (Finset.card_le_one.mp (commonSmall _ _ ((ix.inj false).ne pq))
      _ (Finset.mem_inter.mpr ⟨near_mem.mpr px,near_mem.mpr qx⟩) _ (Finset.mem_inter.mpr ⟨near_mem.mpr py,near_mem.mpr qy⟩))
  · intro p
    exact ⟨sep (d := true) (r := 1) ((Finset.mem_filter.mp ix.secondPure).2.2) p,sep (d := false) (r := 0) ((Finset.mem_filter.mp ix.firstPure).2.2) p⟩
  · exact fun _ _ _ h => h.1
  · exact fun d p r y h => sep (r := r) h.2 y
  · intro d p
    obtain ⟨s,sp,_,hit⟩ := corePureSign K ho (ins d p)
    obtain ⟨r,eq⟩ := ix.allLabels s (Finset.mem_filter.mp sp).1
    subst s
    exact ⟨r,(Finset.mem_inter.mp hit).1,(Finset.mem_filter.mp sp).2.2⟩
  · intro d p
    let x := v d p
    let y := v (!d) p
    obtain ⟨s,sx,dis,allowed⟩ := backup K.disjoint K.width K.covers x {y} (by
      intro z zh; have e := Finset.mem_singleton.mp zh; rw [e]; exact fun zc => negFlip d ((col (!d) p).symm.trans (zc.trans (col d p))))
    have ps := mem_positions.mp sx
    have miss : y ∉ vertices K.A K.B s := fun hit => Finset.disjoint_left.mp dis hit (Finset.mem_singleton_self _)
    have own : y ∈ vertices K.A K.B (f x) := ix.pair d p ▸ (ho y).1
    obtain ⟨r,eq⟩ := dest ps (fun sf => miss (sf ▸ own))
    refine ⟨r,Finset.mem_inter.mpr ⟨eq ▸ ps,mem_sameColor.mpr (col d p)⟩,eq ▸ miss,?_⟩
    intro a ah
    obtain ⟨ax,asc⟩ := Finset.mem_erase.mp ah
    obtain ⟨as',ac⟩ := Finset.mem_inter.mp asc
    obtain ⟨b,by',ab⟩ := allowed a (eq ▸ as') ((mem_sameColor.mp ac).trans (col d p).symm) ax
    have byy : b = y := Finset.mem_singleton.mp by'
    subst b; exact near_mem.mpr ab.symm
  · exact fun _ _ _ h => (Finset.mem_inter.mp h.1).1
  · exact fun _ _ _ h => h.2.1
  · intro d p q r qp l hit
    exact (geo d q p).mpr (near_mem.mp (l.2.2 (Finset.mem_erase.mpr ⟨(ix.inj d).ne qp,Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr (col d q)⟩⟩))).symm
  · intro d p q qp
    have needs : v d p ∈ nearCover (v d q) := mem_nearCover.mpr (.inl ⟨(col d p).trans (col d q).symm,(ix.inj d).ne (Ne.symm qp)⟩)
    obtain ⟨s,sp,cover⟩ := mem_realized K.covers (nearCovers _) (nearMinimal _) needs
    have ps := mem_positions.mp sp
    have miss : v d q ∉ vertices K.A K.B s := by intro hit; have bad := mem_nearCover.mp (cover hit); simp at bad
    have sees (y) (hy : v (!d) y ∈ vertices K.A K.B s) : adj m d q y := (geo d q y).mpr
      ((mem_nearCover.mp (cover hy)).resolve_left (fun same => negFlip d ((col (!d) y).symm.trans (same.1.trans (col d q)))))
    by_cases own : s = f (v d p)
    · exact .inl (sees p (own ▸ ix.pair d p ▸ (ho _).1))
    · obtain ⟨r,eq⟩ := dest ps own
      subst s
      exact .inr ⟨r,ps,miss,sees⟩
  · exact ⟨shut (d := true) (r := 1) ((Finset.mem_filter.mp ix.secondPure).2.2),shut (d := false) (r := 0) ((Finset.mem_filter.mp ix.firstPure).2.2)⟩
  · exact fun d p r h => shut (d := d) (r := r) h.2
  · intro d r p q x pq xp xq lp lq xm
    have localized (a) (la : loc d a r) : v d a ∈ localizedTags K f d (j r) :=
      localizedMem.mpr ⟨ix.tag d a,la.1,v (!d) a,(ix.pair d a).symm,la.2.2⟩
    have width := twoTagsBoundSector K ho (Finset.one_lt_card.mpr ⟨v d p,localized p lp,v d q,localized q lq,(ix.inj d).ne pq⟩)
    let T : Finset V := {v d p,v d q,v d x}
    have card : T.card = 3 := Finset.card_triple_eq_three_iff.mpr ⟨(ix.inj d).ne pq,(ix.inj d).ne (Ne.symm xp),(ix.inj d).ne (Ne.symm xq)⟩
    have sub : T ⊆ sec d r := Finset.insert_subset lp.1 (Finset.insert_subset lq.1 (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xm,mem_sameColor.mpr (col d x)⟩)))
    have eq : T = sec d r := Finset.eq_of_subset_of_card_le sub (card ▸ width)
    change sec d r ⊆ C d
    rw [← eq]
    exact Finset.insert_subset (ins d p) (Finset.insert_subset (ins d q) (Finset.singleton_subset_iff.mpr (ins d x)))
  · intro d p r all unique
    have phys (s) (su : s ∈ unusedSigns f) : sector K (!d) s ⊆ C (!d) := by
      obtain ⟨t,rfl⟩ := ix.allLabels s su
      exact all t
    have outside := exteriorNeighbors K ho pref ix.allTagged (col d p) phys
    have slots : positions K.A K.B (v d p) ⊆ {f (v d p),j r} := by
      intro s sp
      by_cases same : s = f (v d p)
      · exact Finset.mem_insert.mpr (.inl same)
      · obtain ⟨t,eq⟩ := dest (mem_positions.mp sp) same
        have mt : m.mem d p t := by change v d p ∈ vertices K.A K.B (j t); rw [eq]; exact mem_positions.mp sp
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (eq.symm.trans (congrArg j (unique t mt))))
    have bound := (Finset.card_le_card slots).trans (Finset.card_insert_le _ _)
    simp only [Finset.card_singleton] at bound
    have image : (neighbors m d p).image (v (!d)) = near (v d p) ∩ C (!d) := by
      ext y
      constructor
      · rintro hy
        obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_inter.mpr ⟨near_mem.mpr ((geo d p q).mp (Finset.mem_filter.mp qm).2),ins (!d) q⟩
      · intro hy
        obtain ⟨yq,yd⟩ := Finset.mem_inter.mp hy
        obtain ⟨q,eq⟩ := ix.onto (!d) y yd
        exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(geo d p q).mpr (by change plane.Adj (v d p) (ix.v (!d) q); rw [eq]; exact near_mem.mp yq)⟩,eq⟩
    have count := congrArg Finset.card image
    rw [Finset.card_image_of_injective _ (ix.inj (!d))] at count
    have parts := Finset.card_sdiff_add_card_inter (near (v d p)) (C (!d))
    rw [nearFive] at parts
    change (near (v d p) \ C (!d)).card ≤ _ at outside
    omega
end Cached8101.M6
#print axioms Cached8101.M6.fromPlane

