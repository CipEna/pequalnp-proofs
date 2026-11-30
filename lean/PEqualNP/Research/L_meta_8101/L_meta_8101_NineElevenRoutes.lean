import PEqualNP.Research.L_meta_8101.L_meta_8101_LocalRouteBounds
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

structure NineElevenLayout (K : Candidate) (f : V → OperandId 20) (c : Bool) (j h : OperandId 20) : Prop where
  free : ∀ s ∈ freeFor K f c, s = j ∨ s = h
  routes : pencilDestinations K f c ⊆ insert j (unpairedCoreSigns K f c)
  three : (Split.clients K f c j).card = 3
  two : ∀ s ∈ unpairedCoreSigns K f c, (Split.clients K f c s).card = 2
  unique : ∀ p ∈ core K.A K.B c, (Split.lanes K f c p).card ≤ 1

theorem nineElevenRouting (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    (c : Bool) (eleven : (core K.A K.B c).card = 11) (nine : (core K.A K.B (!c)).card = 9) :
    ∃ j h, NineElevenLayout K f c j h := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  let n (s) := (Split.clients K f c s).card
  have om := elevenOmissions K ho pref five eleven.ge
  have tags := (taggedCount ho (!c)).trans five
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have uw : U.card ≤ 4 := by
    have e := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    exact Finset.card_image_le.trans (by omega)
  have bound (s) (su : s ∈ U) : n s ≤ 2 := twoPerOwned K ho pref om (by omega) nine.ge su
  have ucap := incidenceCap U n 2 bound
  have ds : P ⊆ F ∪ U := Finset.filter_subset _ _
  have dis : Disjoint F U := freeOwnedDisjoint K f c
  obtain ⟨h,hf,out⟩ : ∃ s ∈ F, s ∉ P := by
    by_contra! active
    have fs := elevenActiveFree K ho pref five eleven.ge active
    have fc := incidenceCap F n 1 (fun s hs => (fs s hs).2)
    have cover := (liftedDemand K ho pref c ds).1
    rw [Finset.sum_union dis] at cover
    change _ ≤ (∑ s ∈ F, n s) + ∑ s ∈ U, n s at cover
    omega
  let R := F.erase h ∪ U
  have inc : P ⊆ R := by
    intro s hs
    rcases Finset.mem_union.mp (ds hs) with sf|su
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => out (e ▸ hs),sf⟩)
    · exact Finset.mem_union_right _ su
  have er := Finset.card_erase_add_one hf
  have dis' : Disjoint (F.erase h) U := dis.mono_left (Finset.erase_subset _ _)
  have cover := (liftedDemand K ho pref c inc).1
  change (core K.A K.B c).card ≤ ∑ s ∈ F.erase h ∪ U, n s at cover
  rw [Finset.sum_union dis'] at cover
  have fc := incidenceCap (F.erase h) n 3 (fun s _ => Split.clientsCapacity K ho c s)
  obtain ⟨j,sole⟩ := Finset.card_eq_one.mp (show (F.erase h).card = 1 by omega)
  rw [sole,Finset.sum_singleton] at cover
  have jcap : n j ≤ 3 := Split.clientsCapacity K ho c j
  have routing : P ⊆ insert j U := by simpa only [R,sole,Finset.singleton_union] using inc
  refine ⟨j,h,⟨?_,routing,?_,?_,?_⟩⟩
  · intro s sf
    by_cases eq : s = h
    · exact .inr eq
    · exact .inl (Finset.mem_singleton.mp (sole ▸ Finset.mem_erase.mpr ⟨eq,sf⟩))
  · change n j = 3; omega
  · intro s su
    have z := individualFloor (R := U) (n := n) bound (by omega : 8 ≤ ∑ t ∈ U, n t) su
    have b := bound s su
    change n s = 2; omega
  · intro p pd
    apply Split.uniqueOfNoSurplus K ho pref _ pd
    have lo := Finset.sum_le_sum_of_subset (f := n) inc
    change (∑ s ∈ P, n s) ≤ ∑ s ∈ F.erase h ∪ U, n s at lo
    rw [Finset.sum_union dis',sole,Finset.sum_singleton] at lo
    change (∑ s ∈ P, n s) ≤ _
    omega

theorem threeUnpairedTargets (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j h} (lay : NineElevenLayout K f c j h) (eleven : (core K.A K.B c).card = 11)
    (nine : (core K.A K.B (!c)).card = 9) {p} (pu : p ∈ extraOwners K f c) :
    3 ≤ (coreClients K f (!c) p).card := by
  classical
  let D := core K.A K.B c
  let T := tagged f c
  let A := extraOwners K f c
  let n (x) := (coreClients K f (!c) x).card
  have om := elevenOmissions K ho pref five eleven.ge
  have tags := (taggedCount ho (!c)).trans five
  have need := Split.demandLower K ho pref (!c) 2 (fun _ hp =>
    (Split.nineHasTwoBackups K ho pref om (by omega) hp nine.ge).ge)
  simp only [Bool.not_not,five,nine] at need
  have cap (x) (xd : x ∈ A) : n x ≤ 3 := by
    have pd := (Finset.mem_sdiff.mp xd).1
    have pos := Split.lanesPos K ho pref pd
    obtain ⟨s,sl⟩ := Finset.card_pos.mp pos
    obtain ⟨sp,cl⟩ := Split.memLanes.mp sl
    have all := Split.allOnUniqueLane K ho pref sl (lay.unique x pd)
    rcases Finset.mem_insert.mp (lay.routes sp) with eq|su
    · subst s
      have inc : Split.clients K f c j ⊆ sector K c j := fun v hv => (Finset.mem_filter.mp hv).2.1
      have many := Finset.card_le_card inc
      have er := Finset.card_erase_add_one (show x ∈ sector K c j from (Finset.mem_filter.mp cl).2.1)
      have lim := Split.targetsSmall K f c j x (by have := lay.three; omega)
      exact (Finset.card_le_card all).trans (by omega)
    · have er := Finset.card_erase_add_one cl
      obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < ((Split.clients K f c s).erase x).card by have := lay.two s su; omega)
      obtain ⟨qx,qc⟩ := Finset.mem_erase.mp hq
      exact (Finset.card_le_card all).trans (Split.targetsThreeOfUniquePeer K ho pref om sp qx.symm cl qc
        (lay.unique q (Finset.mem_filter.mp qc).1))
  have ct : T.card = 5 := (taggedCount ho c).trans five
  have er : A.card + T.card = D.card := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  have sum : (∑ x ∈ A, n x) + (∑ x ∈ T, n x) = ∑ x ∈ D, n x := Finset.sum_sdiff (taggedInCore ho pref c)
  have tlim := incidenceCap T n 1 (fun x xt => Split.tagTargetCap K ho xt)
  change 5 + 9*2 ≤ ∑ x ∈ D, n x at need
  change D.card = 11 at eleven
  have goal := individualFloor (R := A) (n := n) cap (by omega : 18 ≤ ∑ x ∈ A, n x) pu
  change 3 ≤ n p
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.threeUnpairedTargets
