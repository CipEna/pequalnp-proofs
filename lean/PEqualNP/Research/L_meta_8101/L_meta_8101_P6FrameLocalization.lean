import PEqualNP.Research.L_meta_8101.L_meta_8101_TenEightDeletionFrame
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core vertices near
theorem frameLocalized (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (fr : SmallFrame K f c) (many : 7≤(core K.A K.B (!c)).card)
    {p m} (pd : p∈core K.A K.B (!c)) (mc : color m=c) (mh : m∈vertices K.A K.B (f p)) :
    ∃s∈secondary K f c fr.j ∪ (core K.A K.B c \ tagged f c).image f,
      p∈vertices K.A K.B s ∧ ∀q∈core K.A K.B (!c), q≠p → q∈vertices K.A K.B s → q∈near m := by
  classical
  let D := core K.A K.B (!c)
  have pc := (coreMem.mp pd).1
  obtain ⟨s,dest,ps,loc⟩ := localizedOwnerDestination K ho pref pc (by simpa only [Bool.not_not] using mc) mh
  have rest : ∀q∈D,q≠p → q∈vertices K.A K.B s → q∈near m := by
    intro q qd qp qs
    exact loc (Finset.mem_erase.mpr ⟨qp,Finset.mem_inter.mpr ⟨qs,mem_sameColor.mpr (coreMem.mp qd).1⟩⟩)
  have nj : s≠fr.j := by
    intro eq
    have sub : D.erase p ⊆ near m := by
      intro q qm
      obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qm
      exact rest q qd qp (eq ▸ fr.big qd)
    have count := (Finset.card_le_card sub).trans_eq (nearFive m)
    have sz := Finset.card_erase_add_one (show p∈D from pd)
    change 7≤D.card at many
    omega
  refine ⟨s,?_,(Finset.mem_inter.mp ps).1,rest⟩
  rcases Finset.mem_union.mp (Finset.mem_filter.mp dest).1 with sf|so
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨nj,sf⟩)
  · exact Finset.mem_union_right _ (by simpa only [unpairedCoreSigns,Bool.not_not] using so)

theorem frameDeletion (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (fr : SmallFrame K f c) {p m q} (pc : color p=(!c)) (mc : color m=c)
    (mh : m∈vertices K.A K.B (f p)) (qd : q∈core K.A K.B (!c)) (qp : q≠p) :
    q∈near m ∨
    (∃u∈core K.A K.B c \ tagged f c,p∈vertices K.A K.B (f u) ∧ q∉vertices K.A K.B (f u) ∧ q∈near u) ∨
    ∃s∈secondary K f c fr.j,p∈vertices K.A K.B s ∧ q∉vertices K.A K.B s ∧ q∈omissions K (!c) s := by
  obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
  have sj : s≠fr.j := fun e => omissionAbsent om (e ▸ fr.big qd)
  by_cases own : s=f p
  · exact .inl (omissionPencil (by simpa only [Bool.not_not] using mc) (own ▸ mh) om)
  rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) own) with sf|so
  · exact .inr (.inr ⟨s,Finset.mem_erase.mpr ⟨sj,sf⟩,mem_positions.mp sp,omissionAbsent om,om⟩)
  · obtain ⟨u,um,us⟩ := Finset.mem_image.mp so
    have uc := (coreMem.mp (Finset.mem_sdiff.mp um).1).1
    exact .inr (.inl ⟨u,by simpa only [Bool.not_not] using um,us ▸ mem_positions.mp sp,us ▸ omissionAbsent om,
      omissionPencil uc (us ▸ (ho u).1) om⟩)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.frameLocalized
#print axioms Cached8101.Restricted.frameDeletion
