import PEqualNP.Research.L_meta_8101.L_meta_8101_SixTwelveEightExcluded
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core paired vertices near

noncomputable def cleanRows (K : Candidate) (f : V → OperandId 20) (d : Bool) :=
  tagged f d \ (unpairedCoreSigns K f d).biUnion (sector K d)
noncomputable def omissions (K : Candidate) (d : Bool) (s : OperandId 20) : Finset V := by
  classical
  exact (core K.A K.B d).filter fun q => (sector K d s).Nonempty ∧ q∉vertices K.A K.B s ∧ sector K (!d) s ⊆ near q

theorem cleanCount (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (tr : TwelveRouting K f c) (big : (core K.A K.B c).card=12) :
    2*(paired f).card ≤ (cleanRows K f (!c)).card + 12 := by
  classical
  let W := unpairedCoreSigns K f (!c)
  let U := W.biUnion (sector K (!c))
  have sz : W.card+(paired f).card ≤ 12 := by
    have rc := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
    have tc := taggedCount ho c
    have w : W.card≤(core K.A K.B c \ tagged f c).card := by
      simp only [W,unpairedCoreSigns,Bool.not_not]; exact Finset.card_image_le
    omega
  have cover : U.card ≤ W.card := by
    have cap (s) (h : s∈W) : (sector K (!c) s).card≤1 := by
      simp only [W,unpairedCoreSigns,Bool.not_not] at h
      obtain ⟨w,wm,rfl⟩ := Finset.mem_image.mp h
      exact tr.thin _ (Finset.mem_sdiff.mp wm).1
    simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul W _ 1 cap
  have sp := Finset.card_sdiff_add_card_inter (tagged f (!c)) U
  have ii : (tagged f (!c) ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
  have tc := taggedCount ho (!c)
  change 2*_ ≤ (tagged f (!c) \ U).card + 12
  omega

attribute [local irreducible] omissions freeFor

theorem representedClean (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {d p m j} (pm : p∈cleanRows K f d) (mc : color m=(!d)) (owner : f m=f p)
    (wide : core K.A K.B d ⊆ vertices K.A K.B j) {q} (qm : q∈core K.A K.B d) (ne : q≠p) :
    q∈near m ∨ q∈((freeFor K f d).erase j).biUnion (omissions K d) := by
  classical
  obtain ⟨pt,pw⟩ := Finset.mem_sdiff.mp pm
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have qc := (coreMem.mp qm).1
  have present : p∈nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,ne.symm⟩)
  obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) present
  have sj : s≠j := by intro eq; have := mem_nearCover.mp (ok (eq ▸ wide qm)); simp at this
  have tgt (w) (cw : color w=(!d)) (wm : w∈vertices K.A K.B s) : w ∈near q :=
    near_mem.mpr ((mem_nearCover.mp (ok wm)).resolve_left (fun h => negFlip d (cw.symm.trans (h.1.trans qc))))
  by_cases eq : s=f p
  · have adj := near_mem.mp (tgt m mc (eq.symm ▸ owner ▸ (ho m).1))
    exact .inl (near_mem.mpr adj.symm)
  · have hit := mem_positions.mp sp
    have sec : p∈sector K d s := Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr pc⟩
    have sf := (Finset.mem_union.mp (backupSignDestination K ho pref pc hit eq)).resolve_right
      (fun sw => pw (Finset.mem_biUnion.mpr ⟨s,sw,sec⟩))
    have outside : q∉vertices K.A K.B s := by
      intro h
      have bad := mem_nearCover.mp (ok h)
      simp at bad
    have lim : sector K (!d) s ⊆ near q := fun w wm =>
      tgt w (mem_sameColor.mp (Finset.mem_inter.mp wm).2) (Finset.mem_inter.mp wm).1
    have om : q∈omissions K d s := by unfold omissions; exact Finset.mem_filter.mpr ⟨qm,⟨p,sec⟩,outside,lim⟩
    right
    rw [Finset.mem_biUnion]
    use s
    exact ⟨Finset.mem_erase.mpr ⟨sj,sf⟩,om⟩

theorem cleanPencil {K : Candidate} {f : V → OperandId 20} {d}
    (ho : ∀ v, Owns K.A K.B v (f v)) {E : Finset V}
    (covers : ∀ p∈cleanRows K f d, ∀ m, color m=(!d) → f m=f p → E.erase p ⊆ near m) :
    (2≤(cleanRows K f d).card → E.card≤3) ∧ (4≤(cleanRows K f d).card → E.card≤1) := by
  classical
  let H := cleanRows K f d
  have pair {p r} (ph : p∈H) (rh : r∈H) (pr : p≠r) : ((E.erase p).erase r).card ≤ 1 := by
    have pt := (Finset.mem_sdiff.mp ph).1
    have rt := (Finset.mem_sdiff.mp rh).1
    obtain ⟨m,mc,mp,_⟩ := tagPartner ho pt
    obtain ⟨n,nc,nr,_⟩ := tagPartner ho rt
    have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have rc := mem_sameColor.mp (Finset.mem_filter.mp rt).1
    have mn : m≠n := fun e => pr (sameOwnerInjective ho (pc.trans rc.symm) (mp.symm.trans ((congrArg f e).trans nr)))
    have sub : (E.erase p).erase r ⊆ near m ∩ near n := by
      intro q qh
      obtain ⟨qr,qp⟩ := Finset.mem_erase.mp qh
      exact Finset.mem_inter.mpr ⟨covers p ph m mc mp qp,covers r rh n nc nr (Finset.mem_erase.mpr ⟨qr,(Finset.mem_erase.mp qp).2⟩)⟩
    exact (Finset.card_le_card sub).trans (commonSmall _ _ mn)
  constructor
  · intro two
    obtain ⟨p,ph,r,rh,pr⟩ := Finset.one_lt_card.mp two
    have le := pair ph rh pr
    simp only [Finset.card_erase_eq_ite] at le
    split at le <;> split at le <;> omega
  · intro four
    by_contra! large
    obtain ⟨x,xm,y,ym,xy⟩ := Finset.one_lt_card.mp large
    have er : 2≤((H.erase x).erase y).card := by
      change 4≤H.card at four
      simp only [Finset.card_erase_eq_ite]
      split <;> split <;> omega
    obtain ⟨p,ph,r,rh,pr⟩ := Finset.one_lt_card.mp er
    obtain ⟨py,pxh⟩ := Finset.mem_erase.mp ph
    obtain ⟨px,ph'⟩ := Finset.mem_erase.mp pxh
    obtain ⟨ry,rxh⟩ := Finset.mem_erase.mp rh
    obtain ⟨rx,rh'⟩ := Finset.mem_erase.mp rxh
    exact xy (Finset.card_le_one.mp (pair ph' rh' pr) x (Finset.mem_erase.mpr ⟨rx.symm,Finset.mem_erase.mpr ⟨px.symm,xm⟩⟩)
      y (Finset.mem_erase.mpr ⟨ry.symm,Finset.mem_erase.mpr ⟨py.symm,ym⟩⟩))
end Cached8101.Restricted
#print axioms Cached8101.Restricted.cleanPencil
