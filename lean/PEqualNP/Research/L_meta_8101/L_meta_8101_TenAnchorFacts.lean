import PEqualNP.Research.L_meta_8101.L_meta_8101_TenEightPencilPool
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near omissions
/-- Large deletions by a free secondary sign can only come from a pencil
of an unpaired vertex of the ten-point core. -/
theorem secondaryThinAnchor (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S)
    {c} (a : (core K.A K.B c).card=10) (T : TenPool K f c)
    {s} (sm : s∈secondary K f c T.frame.j) (thin : (sector K c s).card≤1) :
    ∃u∈core K.A K.B c \ tagged f c, sector K c s={u} ∧ omissions K (!c) s⊆near u := by
  classical
  have unused := (Finset.mem_sdiff.mp (Finset.mem_erase.mp sm).2).1
  have sj := (Finset.mem_erase.mp sm).1
  have side : s∉pureSigns K f (!c) := fun hit => sj (Finset.mem_singleton.mp (T.frame.unique ▸ hit))
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  have sr : s∈R := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨unused,side⟩)
  have ne : s≠T.idle := fun e => by subst s; have := T.width; omega
  have two := twoDefects R n 3 (fun t _ => Split.clientsCapacity K ho c t) T.member sr ne
  have load : (core K.A K.B c).card≤∑t∈R,n t := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have five : R.card=5 := T.five
  have z : n T.idle=0 := T.empty
  have pos : 0<n s := by omega
  obtain ⟨u,uc⟩ := Finset.card_pos.mp pos
  obtain ⟨ud,rs⟩ := Finset.mem_filter.mp uc
  have us := rs.1
  have one : sector K c s={u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨us,fun w wm => Finset.card_le_one.mp thin w wm u us⟩
  have col := (coreMem.mp ud).1
  have admissible : Owns K.A K.B u s := ⟨(Finset.mem_inter.mp us).1,fun w wm wc =>
    Finset.mem_singleton.mp (one ▸ (show w∈sector K c s from Finset.mem_inter.mpr ⟨wm,mem_sameColor.mpr (wc.trans col)⟩))⟩
  exact ⟨u,Finset.mem_sdiff.mpr ⟨ud,fun h => tightTagCannotOwnUnused K ho pref tight h unused admissible⟩,one,
    omissionPencil (by simpa only [Bool.not_not] using col) (Finset.mem_inter.mp us).1⟩

theorem someMateOff (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (seven : 7≤(paired f).card) (q : V) (d : Bool) :
    ∃ p∈tagged f d,q≠p ∧ ∃m,color m=(!d) ∧ f m=f p ∧ m∉near q := by
  classical
  let B := (tagged f d).erase q
  have cap : ((near q).image f).card≤5 := Finset.card_image_le.trans_eq (nearFive q)
  have tags := taggedCount ho d
  have count : 6≤B.card := by change 6≤((tagged f d).erase q).card; rw [Finset.card_erase_eq_ite]; split <;> omega
  have inj : Set.InjOn f (B : Set V) := by
    intro x xm y ym eq
    have colorOf {z : V} (zh : z∈B) : color z=d :=
      mem_sameColor.mp (Finset.mem_filter.mp (show z∈tagged f d from (Finset.mem_erase.mp zh).2)).1
    exact sameOwnerInjective ho ((colorOf xm).trans (colorOf ym).symm) eq
  have sz := Finset.card_image_of_injOn inj
  obtain ⟨i,im,off⟩ := Finset.exists_mem_notMem_of_card_lt_card (show ((near q).image f).card<(B.image f).card by omega)
  obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp im
  obtain ⟨pq,pt⟩ : p≠q ∧ p∈tagged f d := Finset.mem_erase.mp pm
  obtain ⟨m,mc,owner,_⟩ := tagPartner ho pt
  exact ⟨p,pt,pq.symm,m,mc,owner,fun h => off (Finset.mem_image.mpr ⟨m,h,owner.trans eq⟩)⟩

theorem freeRow (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (seven : 7≤(paired f).card) {c} (fr : SmallFrame K f c) {q : V}
    (qd : q∈core K.A K.B (!c)) (noPencil : q∉(core K.A K.B c \ tagged f c).biUnion near) :
    ∃s∈secondary K f c fr.j,q∈omissions K (!c) s := by
  classical
  obtain ⟨p,pt,qp,m,mc,owner,moff⟩ := someMateOff K ho seven q (!c)
  have pc : color p=(!c) := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
  have ns : s≠fr.j := fun eq => omissionAbsent om (eq ▸ fr.big qd)
  have no : s≠f p := by
    intro eq
    have mh : m∈vertices K.A K.B s := eq ▸ owner ▸ (ho m).1
    have mq := omissionPencil mc mh om
    exact moff (near_mem.mpr (near_mem.mp mq).symm)
  rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) no) with frs|extra
  · exact ⟨s,Finset.mem_erase.mpr ⟨ns,frs⟩,om⟩
  · obtain ⟨w,wm,ws⟩ := Finset.mem_image.mp extra
    have col := (coreMem.mp (Finset.mem_sdiff.mp wm).1).1
    exact (noPencil (Finset.mem_biUnion.mpr ⟨w,by simpa only [Bool.not_not] using wm,omissionPencil col (ws ▸ (ho w).1) om⟩)).elim

end Cached8101.Restricted
#print axioms Cached8101.Restricted.secondaryThinAnchor
#print axioms Cached8101.Restricted.freeRow
