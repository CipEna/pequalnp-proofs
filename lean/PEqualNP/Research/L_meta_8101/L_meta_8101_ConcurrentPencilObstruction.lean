import PEqualNP.Research.L_meta_8101.L_meta_8101_AllHeavyCharge
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem outsideFan {q : V} {F D : Finset V} (cov : D ⊆ F.biUnion near)
    (through : ∀ a ∈ F, q ∈ near a) {k : V} (out : k ∉ F) (qk : q ∈ near k) :
    Disjoint (D.erase q) (near k) := by
  apply Finset.disjoint_left.mpr
  intro v hv vk
  obtain ⟨vq,vd⟩ := Finset.mem_erase.mp hv
  obtain ⟨a,af,va⟩ := Finset.mem_biUnion.mp (cov vd)
  have ak : a ≠ k := fun e => out (e ▸ af)
  exact vq (Finset.card_le_one.mp (commonSmall a k ak) v (Finset.mem_inter.mpr ⟨va,vk⟩) q
    (Finset.mem_inter.mpr ⟨through a af,qk⟩))

theorem puncturedFan {q : V} {F D : Finset V} (qd : q ∈ D) (width : F.card ≤ 3)
    (cov : D ⊆ F.biUnion near) (through : ∀ a ∈ F, q ∈ near a)
    (cap : ∀ a, (near a ∩ D).card ≤ 4) (k : V) : (near k ∩ D.erase q).card ≤ 3 := by
  by_cases kf : k ∈ F
  · have h := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨through k kf,qd⟩ : q ∈ near k ∩ D)
    have inc : near k ∩ D.erase q ⊆ (near k ∩ D).erase q := by
      intro v hv
      obtain ⟨vk,hv⟩ := Finset.mem_inter.mp hv
      obtain ⟨vq,vd⟩ := Finset.mem_erase.mp hv
      exact Finset.mem_erase.mpr ⟨vq,Finset.mem_inter.mpr ⟨vk,vd⟩⟩
    exact (Finset.card_le_card inc).trans (by have := cap k; omega)
  · have sub : near k ∩ D.erase q ⊆ near k ∩ F.biUnion near := Finset.inter_subset_inter Finset.Subset.rfl ((Finset.erase_subset q D).trans cov)
    exact (Finset.card_le_card sub).trans ((pencilMeets kf).trans width)

theorem noTaggedFan (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Split.Omissions K f c) (tags : 4 ≤ (tagged f c).card) (nine : 9 ≤ (core K.A K.B c).card)
    {q m} (qt : q ∈ tagged f c) (mt : m ∈ tagged f (!c)) (mq : f m = f q)
    {X : Finset V} (hx : X ⊆ extraOwners K f (!c)) (w : X.card ≤ 2)
    (att : ∀ a ∈ X, q ∈ vertices K.A K.B (f a))
    (cov : (core K.A K.B c).erase q ⊆ (insert m X).biUnion near)
    (through : ∀ a ∈ insert m X, q ∈ near a) : False := by
  classical
  let D := core K.A K.B c
  let F := insert m X
  have qd : q ∈ D := taggedInCore ho pref c qt
  have full : D ⊆ F.biUnion near := by
    intro v vd
    by_cases e : v = q
    · exact e ▸ Finset.mem_biUnion.mpr ⟨m,Finset.mem_insert_self _ _,through m (Finset.mem_insert_self _ _)⟩
    · exact cov (Finset.mem_erase.mpr ⟨e,vd⟩)
  have fw : F.card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
  have geom := puncturedFan qd fw full through (Split.corePencilsAtMostFour K ho pref c om tags)
  have er := Finset.card_erase_add_one qt
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < ((tagged f c).erase q).card by omega)
  obtain ⟨pq,pt⟩ := Finset.mem_erase.mp hp
  have pd : p ∈ D := taggedInCore ho pref c pt
  obtain ⟨z,zt,zp,W,hw,ww,_,uses⟩ := Split.taggedUsable K ho pref om tags pt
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
  have b := (Finset.card_le_card incl).trans (meetUnionCap (D.erase q) (Y.erase k) 3 (fun a _ => geom a))
  have e := Finset.card_erase_add_one ky
  have eq := Finset.card_erase_add_one qd
  have ep := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨pq,pd⟩ : p ∈ D.erase q)
  change S.card + 1 = _ at ep
  change 9 ≤ D.card at nine
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.noTaggedFan
