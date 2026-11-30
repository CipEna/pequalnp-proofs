import PEqualNP.Research.L_meta_8101.L_meta_8101_NineFrameExchange
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices
theorem cleanNoFan (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c D} (clean : Clean K f c D) (tags : 5 ≤ (D ∩ tagged f c).card) (eight : 8 ≤ D.card)
    {q m} (qd : q ∈ D) (qt : q ∈ tagged f c) (mt : m ∈ tagged f (!c)) (mq : f m = f q)
    {X : Finset V} (hx : X ⊆ extraOwners K f (!c)) (w : X.card ≤ 2)
    (att : ∀ a ∈ X, q ∈ vertices K.A K.B (f a))
    (cov : D.erase q ⊆ (insert m X).biUnion near)
    (through : ∀ a ∈ insert m X, q ∈ near a) : False := by
  classical
  let F := insert m X
  let M := D ∩ tagged f c
  have qm : q ∈ M := Finset.mem_inter.mpr ⟨qd,qt⟩
  have full : D ⊆ F.biUnion near := by
    intro v vd
    by_cases e : v = q
    · exact e ▸ Finset.mem_biUnion.mpr ⟨m,Finset.mem_insert_self _ _,through m (Finset.mem_insert_self _ _)⟩
    · exact cov (Finset.mem_erase.mpr ⟨e,vd⟩)
  have fw : F.card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
  have geom := puncturedFan qd fw full through (corePencilsAtMostFour K ho pref c clean.sub clean.rows clean.tags)
  have er := Finset.card_erase_add_one qm
  have mark : M.erase q ⊆ D.erase q := Finset.erase_subset_erase _ Finset.inter_subset_left
  have de := Finset.card_erase_add_one qd
  change 8 ≤ D.card at eight
  have limit := fewTwoPencilDeletions (D := D.erase q) (T := M.erase q) (by omega) mark geom (by
    intro p hp
    obtain ⟨pq,pm⟩ := Finset.mem_erase.mp hp
    have pd := (Finset.mem_inter.mp pm).1
    have pt := (Finset.mem_inter.mp pm).2
    obtain ⟨z,zt,zp,W,hw,ww,_,uses⟩ := taggedUsable K ho pref clean.sub clean.rows clean.tags pm
    let Y := insert z W
    have width : Y.card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
    have yc : D.erase p ⊆ Y.biUnion near := by
      intro v hv
      rcases uses v hv with own|⟨a,aw,va,_⟩
      · exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_self _ _,own⟩
      · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_of_mem aw,va⟩
    obtain ⟨k,ky,out,qk⟩ : ∃ k ∈ Y, k ∉ F ∧ q ∈ near k := by
      rcases uses q (Finset.mem_erase.mpr ⟨pq.symm,qd⟩) with own | ⟨a,aw,qa,miss⟩
      · refine ⟨z,Finset.mem_insert_self _ _,?_,own⟩
        intro zf
        rcases Finset.mem_insert.mp zf with zm|zx
        · have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
          have qc := mem_sameColor.mp (Finset.mem_filter.mp qt).1
          exact pq (sameOwnerInjective ho (pc.trans qc.symm) (zp.symm.trans ((congrArg f zm).trans mq)))
        · exact (Finset.mem_sdiff.mp (hx zx)).2 zt
      · refine ⟨a,Finset.mem_insert_of_mem aw,?_,qa⟩
        intro af
        rcases Finset.mem_insert.mp af with am|ax
        · exact (Finset.mem_sdiff.mp (hw aw)).2 (am ▸ mt)
        · exact miss (att a ax)
    have apart := outsideFan full through out qk
    let S := (D.erase q).erase p
    have incl : S ⊆ D.erase q ∩ (Y.erase k).biUnion near := by
      intro v hv
      obtain ⟨vp,vq⟩ := Finset.mem_erase.mp hv
      obtain ⟨a,ay,va⟩ := Finset.mem_biUnion.mp (yc (Finset.mem_erase.mpr ⟨vp,(Finset.mem_erase.mp vq).2⟩))
      exact Finset.mem_inter.mpr ⟨vq,Finset.mem_biUnion.mpr ⟨a,Finset.mem_erase.mpr
        ⟨fun e => Finset.disjoint_left.mp apart vq (e ▸ va),ay⟩,va⟩⟩
    have size := Finset.card_erase_add_one ky
    exact ⟨Y.erase k,by omega,fun v hv => (Finset.mem_inter.mp (incl hv)).2⟩)
  change 5 ≤ M.card at tags
  omega
theorem cleanTwoOnPencil (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c D} (clean : Clean K f (!c) D) (tags : 5 ≤ (D ∩ tagged f (!c)).card)
    (nine : 8 ≤ D.card) {s q} (qd : q ∈ D)
    (loc : sector K c s ⊆ near q) : (Split.clients K f c s).card ≤ 2 := by
  classical
  let L := Split.clients K f c s
  let S := sector K c s
  by_contra! many
  change 2 < L.card at many
  have qc := (coreMem.mp (clean.sub qd)).1
  have inc : L ⊆ S := fun p hp => (Finset.mem_filter.mp hp).2.1
  have le := Finset.card_le_card inc
  have qhit (p) (hp : p ∈ L) : q ∈ vertices K.A K.B (f p) := by
    obtain ⟨y,_,hit,nearY⟩ := (Finset.mem_filter.mp hp).2.2
    have eq : y = q := by
      by_contra neq
      have sub : S.erase p ⊆ near y ∩ near q := fun z hz => Finset.mem_inter.mpr ⟨nearY hz,loc (Finset.mem_erase.mp hz).2⟩
      have b := (Finset.card_le_card sub).trans (commonSmall y q neq)
      have e := Finset.card_erase_add_one (inc hp)
      omega
    exact eq ▸ hit
  let F := backupsOf K f (!c) q
  have wF : F.card ≤ 2 := actualBackupWidth K ho (clean.sub qd)
  have unpaired {p} (hp : p ∈ L) (nt : p ∉ tagged f c) : p ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,qhit p hp⟩
    simp only [Bool.not_not]
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).1,nt⟩
  obtain ⟨m,ml,mt⟩ : ∃ p ∈ L, p ∈ tagged f c := by
    by_contra! no
    have sub : L ⊆ F := fun p hp => unpaired hp (no p hp)
    have z := Finset.card_le_card sub
    omega
  have matchQ (p) (hp : p ∈ L) (pt : p ∈ tagged f c) : f p = f q := by
    obtain ⟨z,zc,zp,sh⟩ := tagPartner ho pt
    have hit := qhit p hp
    rw [sh,Finset.mem_insert,Finset.mem_singleton] at hit
    have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have qz := hit.resolve_left (fun e => negFlip c (qc.symm.trans ((congrArg color e).trans pc)))
    exact zp.symm.trans (congrArg f qz.symm)
  have mq := matchQ m ml mt
  have qt : q ∈ tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr qc,mq ▸ (Finset.mem_filter.mp mt).2⟩
  have rem : L.erase m ⊆ F := by
    intro p hp
    obtain ⟨pm,pl⟩ := Finset.mem_erase.mp hp
    apply unpaired pl
    intro pt
    have col := (mem_sameColor.mp (Finset.mem_filter.mp pt).1).trans (mem_sameColor.mp (Finset.mem_filter.mp mt).1).symm
    exact pm (sameOwnerInjective ho col ((matchQ p pl pt).trans mq.symm))
  have e := Finset.card_erase_add_one ml
  have eq := Finset.eq_of_subset_of_card_le rem (by omega)
  obtain ⟨z,zt,zq,X,hx,xw,att,uses⟩ := taggedUsable K ho pref clean.sub clean.rows clean.tags (Finset.mem_inter.mpr ⟨qd,qt⟩)
  have zm : z = m := sameOwnerInjective ho
    ((by simpa only [Bool.not_not] using mem_sameColor.mp (Finset.mem_filter.mp zt).1 : color z = c).trans
      (mem_sameColor.mp (Finset.mem_filter.mp mt).1).symm) (zq.trans mq.symm)
  have xL : X ⊆ L := by
    intro a ax
    have af : a ∈ F := Finset.mem_filter.mpr ⟨hx ax,att a ax⟩
    exact (Finset.mem_erase.mp (show a ∈ L.erase m from eq ▸ af)).2
  apply cleanNoFan K ho pref clean tags nine qd qt zt zq hx xw att
  · intro v hv
    rcases uses v hv with vz|⟨a,ax,va,_⟩
    · exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_self _ _,vz⟩
    · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_of_mem ax,va⟩
  · intro a ha
    have al : a ∈ L := (Finset.mem_insert.mp ha).elim (fun az => (az.trans zm) ▸ ml) (fun ax => xL ax)
    exact near_mem.mpr (near_mem.mp (loc (inc al))).symm

theorem cleanOneTriple (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) 
    {c D} (clean : Clean K f (!c) D) (tags : 5 ≤ (D ∩ tagged f (!c)).card) (eight : 8 ≤ D.card) :
    (D.filter fun w => 3 ≤ (Split.clients K f c (f w)).card).card ≤ 1 := by
  classical
  apply eightUniqueDeletion eight (corePencilsAtMostFour K ho pref (!c) clean.sub clean.rows clean.tags)
    (fun _ => eightArbitraryPair K ho pref clean.sub clean.rows clean.tags eight)
  intro w wh
  obtain ⟨wd,triple⟩ := Finset.mem_filter.mp wh
  obtain ⟨X,hx,wid,att,uses⟩ := clean.rows w wd
  refine ⟨X,wid,?_⟩
  intro q qd
  by_contra out
  have own := (uses q qd).resolve_right (fun ⟨a,ax,qa,_⟩ => out (Finset.mem_biUnion.mpr ⟨a,ax,qa⟩))
  have line : sector K c (f w) ⊆ near q := by
    intro p hp
    apply near_mem.mpr
    exact own p (Finset.mem_inter.mp hp).1 (by simpa only [Bool.not_not] using mem_sameColor.mp (Finset.mem_inter.mp hp).2)
  have cap := cleanTwoOnPencil K ho pref (c := c) clean tags eight (Finset.mem_erase.mp qd).2 line
  omega

theorem cleanNineTwoBackups (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p D} (clean : Clean K f c D) (pd : p ∈ D)
    (large : 9 ≤ D.card) : (backupsOf K f c p).card = 2 := by
  classical
  obtain ⟨y,hy,opp⟩ := otherOnOwned ho (clean.sub pd)
  have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
  obtain ⟨X,hx,_,attends,uses⟩ := clean.rows p pd
  have incl : X ⊆ backupsOf K f c p := fun w hw => Finset.mem_filter.mpr ⟨hx hw,attends w hw⟩
  have le := Finset.card_le_card incl
  have cap := actualBackupWidth K ho (clean.sub pd)
  by_contra ne
  have ins := Finset.card_insert_le y X
  have bound := nineArbitraryPair K ho pref clean.sub clean.rows clean.tags large (X := insert y X) (by omega)
  have sub : D.erase p ⊆ D ∩ (insert y X).biUnion near := by
    intro q hq
    refine Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hq).2,?_⟩
    rcases uses q hq with all | ⟨w,wx,qw,_⟩
    · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (all y hy yc).symm⟩
    · exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem wx,qw⟩
  have b := (Finset.card_le_card sub).trans bound
  have erased := Finset.card_erase_add_one pd
  omega

end Cached8101.Restricted
#print axioms Cached8101.Restricted.cleanOneTriple
#print axioms Cached8101.Restricted.cleanNineTwoBackups
