import PEqualNP.Research.L_meta_8101.L_meta_8101_OwnerSaturation
import PEqualNP.Research.L_meta_8101.L_meta_8101_UniquePureTen
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore onlyThreeMeet unionSize tenForcesTwo)
theorem tightTagCannotOwnUnused (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c a i} (atg : a ∈ tagged f c)
    (unused : i ∈ unusedSigns f) (ow : Owns K.A K.B a i) : False := by
  have pd := taggedInCore ho pref c atg
  have ok := Matching.memEligible.mpr ⟨ow,fun ex => ((coreMem.mp pd).2 ex).elim⟩
  exact Matching.unusedOutside K ho pref tight unused ok (Matching.allTaggedInside K ho pref tight c atg)
theorem matchedAvoidTaggedPencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S : Finset V} (tight : Matching.TightSet K (paired f).card S) (many : 4 ≤ (paired f).card) {c j} (unique : pureSigns K f c = {j})
    {p a} (pt : p ∈ tagged f c) (atg : a ∈ tagged f (!c)) (ne : f p ≠ f a) :
    (near a ∩ (core K.A K.B c).erase p).card ≤ 3 := by
  classical
  have pd := taggedInCore ho pref c pt
  have pc := (coreMem.mp pd).1
  have ac := mem_sameColor.mp (Finset.mem_filter.mp atg).1
  obtain ⟨broad,hits⟩ := pureWitnesses K ho unique pd
  have choose (i) (ir : i ∈ (positions K.A K.B p).erase j) : ∃ w ∈ sector K (!c) i, w ≠ a := by
    by_contra! only
    obtain ⟨y,ys⟩ := hits i ir
    have ai : a ∈ vertices K.A K.B i := only y ys ▸ (Finset.mem_inter.mp ys).1
    have admit : Owns K.A K.B a i := ⟨ai,fun w hi wc => only w (Finset.mem_inter.mpr ⟨hi,mem_sameColor.mpr (wc.trans ac)⟩)⟩
    by_cases eq : i = f p
    · obtain ⟨m,mc,mp,_⟩ := tagPartner ho pt
      have ms : m ∈ sector K (!c) i := Finset.mem_inter.mpr ⟨eq ▸ mp ▸ (ho m).1,mem_sameColor.mpr mc⟩
      exact ne (mp.symm.trans (congrArg f (only m ms)))
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp (Finset.mem_erase.mp ir).2) eq) with free|own
    · exact tightTagCannotOwnUnused K ho pref tight atg (Finset.mem_sdiff.mp free).1 admit
    · obtain ⟨w,wu,wi⟩ := Finset.mem_image.mp own
      obtain ⟨wd,wt⟩ := Finset.mem_sdiff.mp wu
      have ws : w ∈ sector K (!c) i := Finset.mem_inter.mpr ⟨wi ▸ (ho w).1,mem_sameColor.mpr (coreMem.mp wd).1⟩
      exact wt (only w ws ▸ atg)
  obtain ⟨X,avoid,width,cov⟩ := chosenPencils K broad pd choose
  exact (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl cov)).trans
    ((pencilMeets (fun ax => avoid a ax rfl)).trans width)

theorem matchedNoTaggedFull (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S : Finset V} (tight : Matching.TightSet K (paired f).card S) (many : 4 ≤ (paired f).card) {c j} (unique : pureSigns K f c = {j})
    {a} (atg : a ∈ tagged f (!c)) (full : near a ⊆ core K.A K.B c) : False := by
  have n := taggedCount ho c
  obtain ⟨p,pt,q,qt,pq⟩ := Finset.one_lt_card.mp (show 1 < (tagged f c).card by omega)
  have diff : f p ≠ f q := fun eq => pq (sameOwnerInjective ho
    ((mem_sameColor.mp (Finset.mem_filter.mp pt).1).trans (mem_sameColor.mp (Finset.mem_filter.mp qt).1).symm) eq)
  have deny (r) (rt : r ∈ tagged f c) (ne : f r ≠ f a) : False := by
    have lo := fourAfterOmit (p := r) full
    have hi := matchedAvoidTaggedPencil K ho pref tight many unique rt atg ne
    omega
  by_cases eq : f p = f a
  · exact deny q qt (fun e => diff (eq.trans e.symm))
  · exact deny p pt eq

theorem matchedImpossibleTwoFull (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S : Finset V} (tight : Matching.TightSet K (paired f).card S) (many : 4 ≤ (paired f).card) {c j} (unique : pureSigns K f c = {j})
    (size : (core K.A K.B c).card = 11) {X : Finset V} (two : X.card = 2)
    (colorX : X ⊆ sameColor (!c)) (full : X.biUnion near ⊆ core K.A K.B c) : False := by
  classical
  let D := core K.A K.B c
  let R := D \ X.biUnion near
  obtain ⟨a,ax,b,bx,ab⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  have cnt := Finset.card_union_add_card_inter (near a) (near b)
  rw [nearFive,nearFive] at cnt
  have meet := commonSmall a b ab
  have both : near a ∪ near b ⊆ X.biUnion near := by
    intro v hv
    rcases Finset.mem_union.mp hv with va|vb
    · exact Finset.mem_biUnion.mpr ⟨a,ax,va⟩
    · exact Finset.mem_biUnion.mpr ⟨b,bx,vb⟩
  have le := Finset.card_le_card both
  have cap := unionSize X colorX
  have e := Finset.card_sdiff_add_card_eq_card full
  change R.card + _ = _ at e
  have residual : R.card = 2 := by omega
  let T := tagged f c
  have tsize : T.card = (paired f).card := taggedCount ho c
  have tc := Finset.card_sdiff_add_card_inter T R
  have ti : (T ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (show 1 < (T \ R).card by omega)
  have line {z : V} (hz : z ∈ T \ R) : ∃ l, color l = !c ∧ f l = f z ∧ R ⊆ near l := by
    obtain ⟨zt,zr⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨Y,_,wy,covers,l,ly,lc,eq⟩ := uniquePureCover K ho pref unique zt
    have force : X ⊆ Y := by
      intro a ax
      by_contra absent
      have sub : (near a).erase z ⊆ near a ∩ Y.biUnion near := by
        intro v hv
        obtain ⟨vz,va⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_inter.mpr ⟨va,covers (Finset.mem_erase.mpr
          ⟨vz,full (Finset.mem_biUnion.mpr ⟨a,ax,va⟩)⟩)⟩
      have b := (Finset.card_le_card sub).trans (onlyThreeMeet absent wy)
      rw [Finset.card_erase_eq_ite,nearFive] at b
      split at b <;> omega
    have taggedL : l ∈ tagged f (!c) := by
      apply Finset.mem_filter.mpr
      exact ⟨mem_sameColor.mpr lc,eq ▸ (Finset.mem_filter.mp zt).2⟩
    have lx : l ∉ X := fun h => matchedNoTaggedFull K ho pref tight many unique taggedL (fun v hv => full (Finset.mem_biUnion.mpr ⟨l,h,hv⟩))
    have count := Finset.card_sdiff_add_card_eq_card force
    have once : (Y \ X).card ≤ 1 := by omega
    refine ⟨l,lc,eq,?_⟩
    intro v vr
    obtain ⟨vd,vs⟩ := Finset.mem_sdiff.mp vr
    have vz : v ≠ z := fun e => zr (e ▸ vr)
    obtain ⟨a,ay,va⟩ := Finset.mem_biUnion.mp (covers (Finset.mem_erase.mpr ⟨vz,vd⟩))
    have ax : a ∉ X := fun h => vs (Finset.mem_biUnion.mpr ⟨a,h,va⟩)
    exact (Finset.card_le_one.mp once a (Finset.mem_sdiff.mpr ⟨ay,ax⟩) l (Finset.mem_sdiff.mpr ⟨ly,lx⟩)) ▸ va
  obtain ⟨l,_,lp,rl⟩ := line hp
  obtain ⟨m,_,mq,rm⟩ := line hq
  have cp := mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  have cq := mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1
  have lm : l ≠ m := fun e => pq (sameOwnerInjective ho (cp.trans cq.symm)
    (lp.symm.trans ((congrArg f e).trans mq)))
  have incl : R ⊆ near l ∩ near m := fun v hv => Finset.mem_inter.mpr ⟨rl hv,rm hv⟩
  have b := (Finset.card_le_card incl).trans (commonSmall l m lm)
  omega

theorem matchedUniquePureTen (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S : Finset V} (tight : Matching.TightSet K (paired f).card S) (many : 4 ≤ (paired f).card) {c j} (unique : pureSigns K f c = {j}) :
    (core K.A K.B c).card ≤ 10 := by
  classical
  by_contra! big
  let D := core K.A K.B c
  have size : D.card = 11 := by
    have b := uniquePureEleven K ho pref unique (many.trans_eq (taggedCount ho c).symm)
    change (core K.A K.B c).card = 11
    omega
  have del (p) (pd : p ∈ D) : PencilCover (D.erase p) 3 := by
    obtain ⟨br,hit⟩ := pureWitnesses K ho unique pd
    obtain ⟨X,_,w,cov⟩ := chosenPencils K (P := fun _ => True) br pd
      (fun i hi => (hit i hi).elim fun x hx => ⟨x,hx,True.intro⟩)
    exact ⟨X,w,cov⟩
  obtain ⟨X,xw,xc⟩ := threeAfterDeletion (by omega : 11 ≤ D.card) del
  have tn := taggedCount ho (!c)
  obtain ⟨a,atg,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (show X.card < (tagged f (!c)).card by omega)
  obtain ⟨p,pc,pa,_⟩ := tagPartner ho atg
  simp only [Bool.not_not] at pc
  have pt : p ∈ tagged f c := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pa ▸ (Finset.mem_filter.mp atg).2⟩
  obtain ⟨Y,ycol,yw,yc,m,my,mc,mp⟩ := uniquePureCover K ho pref unique pt
  have ma : m = a := sameOwnerInjective ho (mc.trans (mem_sameColor.mp (Finset.mem_filter.mp atg).1).symm) (mp.trans pa)
  have ne : Y ≠ X := fun eq => out (ma ▸ eq ▸ my)
  have sub : D.erase p ⊆ Y.biUnion near ∩ X.biUnion near := fun q hq =>
    Finset.mem_inter.mpr ⟨yc hq,xc (Finset.mem_erase.mp hq).2⟩
  have er := Finset.card_erase_add_one (show p ∈ D from taggedInCore ho pref c pt)
  obtain ⟨two,full,sz⟩ := tenForcesTwo ycol yw xw ne ((show 10 ≤ (D.erase p).card by omega).trans (Finset.card_le_card sub))
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  apply matchedImpossibleTwoFull K ho pref tight many unique size two (Finset.inter_subset_left.trans ycol)
  intro q hq
  exact (Finset.mem_erase.mp (show q ∈ D.erase p from eq ▸ full hq)).2

end Cached8101.Restricted
#print axioms Cached8101.Restricted.matchedUniquePureTen
