import PEqualNP.Research.L_meta_8101.L_meta_8101_TenAnchorFacts
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near
noncomputable def thinSecondaries (K : Candidate) (f : V → OperandId 20) (c : Bool) (j) :=
  (secondary K f c j).filter fun s => (sector K c s).card≤1
theorem oneThinSecondary (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (a : (core K.A K.B c).card=10) (T : TenPool K f c) : (thinSecondaries K f c T.frame.j).card≤1 := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  have five : R.card=5 := T.five
  have dem : (core K.A K.B c).card≤∑s∈R,n s := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have ez := Finset.card_erase_add_one T.member
  change (R.erase T.idle).card+1=R.card at ez
  have sz := Finset.sum_erase_add R n T.member
  have z : n T.idle=0 := T.empty
  have cond {s} (sm : s∈thinSecondaries K f c T.frame.j) : s∈R.erase T.idle ∧ n s≤1 := by
    obtain ⟨sec,w⟩ := Finset.mem_filter.mp sm
    obtain ⟨sj,sf⟩ := Finset.mem_erase.mp sec
    have su := (Finset.mem_sdiff.mp sf).1
    have ns : s∉pureSigns K f (!c) := fun h => sj (Finset.mem_singleton.mp (T.frame.unique ▸ h))
    have ne : s≠T.idle := fun e => by subst s; have := T.width; omega
    exact ⟨Finset.mem_erase.mpr ⟨ne,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨su,ns⟩)⟩,
      (Finset.card_le_card (show Split.clients K f c s ⊆ sector K c s from fun _ h => (Finset.mem_filter.mp h).2.1)).trans w⟩
  apply Finset.card_le_one.mpr
  intro s sm t tm
  by_contra ne
  have ss := cond sm
  have tt := cond tm
  have bd := twoDefects (R.erase T.idle) n 3 (fun r _ => Split.clientsCapacity K ho c r) ss.1 tt.1 (Ne.symm ne)
  omega

/-- For a tagged row p, its two spare positions must account for every
different row outside its mate's pencil. -/
theorem deletionAlternatives (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (T : TenPool K f c) {p m q} (pt : p∈tagged f (!c)) (mc : color m=c) (mate : f m=f p)
    (qd : q∈core K.A K.B (!c)) (qp : q≠p) :
    q∈near m ∨
    (∃u∈core K.A K.B c \ tagged f c,p∈vertices K.A K.B (f u) ∧ q∉vertices K.A K.B (f u) ∧ q∈near u) ∨
    ∃s∈secondary K f c T.frame.j,p∈vertices K.A K.B s ∧ q∉vertices K.A K.B s ∧ q∈omissions K (!c) s := by
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
  have sj : s≠T.frame.j := fun e => omissionAbsent om (e ▸ T.frame.big qd)
  by_cases own : s=f p
  · exact .inl (omissionPencil (by simpa only [Bool.not_not] using mc) (own ▸ mate ▸ (ho _).1) om)
  rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) own) with sf|so
  · exact .inr (.inr ⟨s,Finset.mem_erase.mpr ⟨sj,sf⟩,mem_positions.mp sp,omissionAbsent om,om⟩)
  · obtain ⟨u,um,us⟩ := Finset.mem_image.mp so
    have uc := (coreMem.mp (Finset.mem_sdiff.mp um).1).1
    exact .inr (.inl ⟨u,by simpa only [Bool.not_not] using um,us ▸ mem_positions.mp sp,us ▸ omissionAbsent om,
      omissionPencil uc (us ▸ (ho u).1) om⟩)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.oneThinSecondary
#print axioms Cached8101.Restricted.deletionAlternatives
