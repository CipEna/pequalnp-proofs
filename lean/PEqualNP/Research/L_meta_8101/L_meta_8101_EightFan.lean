import PEqualNP.Research.L_meta_8101.L_meta_8101_FewTwoPencilDeletions
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem noTaggedFanEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Split.Omissions K f c) (tags : 5 ≤ (tagged f c).card) (eight : 8 ≤ (core K.A K.B c).card)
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
  have geom := puncturedFan qd fw full through (Split.corePencilsAtMostFour K ho pref c om (by omega))
  have er := Finset.card_erase_add_one qt
  have mark : (tagged f c).erase q ⊆ D.erase q := Finset.erase_subset_erase _ (taggedInCore ho pref c)
  have de := Finset.card_erase_add_one qd
  change 8 ≤ D.card at eight
  have limit := fewTwoPencilDeletions (D := D.erase q) (T := (tagged f c).erase q) (by omega) mark geom (by
    intro p hp
    obtain ⟨pq,pt⟩ := Finset.mem_erase.mp hp
    have pd : p ∈ D := taggedInCore ho pref c pt
    obtain ⟨z,zt,zp,W,hw,ww,_,uses⟩ := Split.taggedUsable K ho pref om (by omega) pt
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
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.noTaggedFanEight
