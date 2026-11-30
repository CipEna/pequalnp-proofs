import PEqualNP.Research.L_meta_8101.L_meta_8101_ConcurrentPencilObstruction
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem twoPerOwned (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Split.Omissions K f (!c)) (tags : 4 ≤ (tagged f (!c)).card)
    (nine : 9 ≤ (core K.A K.B (!c)).card) {s} (su : s ∈ unpairedCoreSigns K f c) :
    (Split.clients K f c s).card ≤ 2 := by
  classical
  let L := Split.clients K f c s
  let S := sector K c s
  by_contra! many
  change 2 < L.card at many
  obtain ⟨w,wu,ws⟩ := Finset.mem_image.mp su
  obtain ⟨q,qde,pencil⟩ := Split.nineOwnedPencil K ho pref om tags (Finset.mem_sdiff.mp wu).1 nine
  have qd := (Finset.mem_erase.mp qde).2
  have qc := (coreMem.mp qd).1
  have loc : S ⊆ near q := fun p hp => near_mem.mpr (pencil p (ws ▸ (Finset.mem_inter.mp hp).1)
    (by simpa only [Bool.not_not] using mem_sameColor.mp (Finset.mem_inter.mp hp).2))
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
  have wF : F.card ≤ 2 := actualBackupWidth K ho qd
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
  obtain ⟨z,zt,zq,X,hx,xw,att,uses⟩ := Split.taggedUsable K ho pref om tags qt
  have zm : z = m := sameOwnerInjective ho
    ((by simpa only [Bool.not_not] using mem_sameColor.mp (Finset.mem_filter.mp zt).1 : color z = c).trans
      (mem_sameColor.mp (Finset.mem_filter.mp mt).1).symm) (zq.trans mq.symm)
  have xL : X ⊆ L := by
    intro a ax
    have af : a ∈ F := Finset.mem_filter.mpr ⟨hx ax,att a ax⟩
    exact (Finset.mem_erase.mp (show a ∈ L.erase m from eq ▸ af)).2
  apply noTaggedFan K ho pref om tags nine qt zt zq hx xw att
  · intro v hv
    rcases uses v hv with vz|⟨a,ax,va,_⟩
    · exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_self _ _,vz⟩
    · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_of_mem ax,va⟩
  · intro a ha
    have al : a ∈ L := (Finset.mem_insert.mp ha).elim (fun az => (az.trans zm) ▸ ml) (fun ax => xL ax)
    exact near_mem.mpr (near_mem.mp (loc (inc al))).symm

end Cached8101.Restricted
#print axioms Cached8101.Restricted.twoPerOwned
