import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveOppositeSmall
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

/-- Two different clients either localize on the same pencil, or the sign
has at most three vertices of their color. -/
theorem twoClientShape (K : Candidate) (f : V → OperandId 20) (c s)
    (two : 2 ≤ (clients K f c s).card) :
    (sector K c s).card ≤ 3 ∨ ∃ y, color y = !c ∧ sector K c s ⊆ near y := by
  classical
  let S := sector K c s
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp two
  have pp : routes K f c s p := (Finset.mem_filter.mp hp).2
  have qq : routes K f c s q := (Finset.mem_filter.mp hq).2
  obtain ⟨y,yc,_,a⟩ := pp.2
  obtain ⟨z,_,_,b⟩ := qq.2
  by_cases eq : y = z
  · refine .inr ⟨y,yc,?_⟩
    intro w hw
    by_cases wp : w = p
    · exact eq ▸ b (Finset.mem_erase.mpr ⟨wp ▸ pq,hw⟩)
    · exact a (Finset.mem_erase.mpr ⟨wp,hw⟩)
  · have sub : (S.erase p).erase q ⊆ near y ∩ near z := by
      intro w hw
      obtain ⟨wq,ws⟩ := Finset.mem_erase.mp hw
      exact Finset.mem_inter.mpr ⟨a ws,b (Finset.mem_erase.mpr ⟨wq,(Finset.mem_erase.mp ws).2⟩)⟩
    have le := (Finset.card_le_card sub).trans (commonSmall y z eq)
    have ep := Finset.card_erase_add_one (show p ∈ S from pp.1)
    have eq' := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨pq.symm,qq.1⟩ : q ∈ S.erase p)
    left
    change S.card ≤ 3
    omega

theorem twoClientUnionSize (K : Candidate) (f : V → OperandId 20) (c : Bool) (F : Finset (OperandId 20))
    (many : ∀ s ∈ F, 2 ≤ (clients K f c s).card) : (F.biUnion (sector K c)).card ≤ 4 * F.card + 1 := by
  classical
  let L := F.filter fun s => 3 < (sector K c s).card
  have inc : L ⊆ F := Finset.filter_subset _ _
  have pencil (s : L) : ∃ y, color y = !c ∧ sector K c s.val ⊆ near y :=
    (twoClientShape K f c s.val (many _ (inc s.property))).resolve_left (Nat.not_le.mpr (Finset.mem_filter.mp s.property).2)
  let center (s : L) := (pencil s).choose
  let Z := Finset.univ.image center
  have zc : Z ⊆ sameColor (!c) := by
    intro w hw
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hw
    exact mem_sameColor.mpr (pencil s).choose_spec.1
  have sub : L.biUnion (sector K c) ⊆ Z.biUnion near := by
    intro v hv
    obtain ⟨s,hs,vs⟩ := Finset.mem_biUnion.mp hv
    let i : L := ⟨s,hs⟩
    exact Finset.mem_biUnion.mpr ⟨center i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,(pencil i).choose_spec.2 vs⟩
  have cz : Z.card ≤ L.card := Finset.card_image_le.trans_eq (by simp)
  have cap := (Finset.card_le_card sub).trans (SixCore.unionSize Z zc)
  have small (s) (hs : s ∈ F \ L) : (sector K c s).card ≤ 3 := by
    obtain ⟨sf,out⟩ := Finset.mem_sdiff.mp hs
    exact Nat.not_lt.mp (fun h => out (Finset.mem_filter.mpr ⟨sf,h⟩))
  have cc := Finset.card_biUnion_le_card_mul (F \ L) (sector K c) 3 small
  have parts := Finset.card_sdiff_add_card_eq_card inc
  have union : F.biUnion (sector K c) = (F \ L).biUnion (sector K c) ∪ L.biUnion (sector K c) := by
    rw [← Finset.union_biUnion,Finset.sdiff_union_of_subset inc]
  rw [union]
  have le := Finset.card_union_le ((F \ L).biUnion (sector K c)) (L.biUnion (sector K c))
  omega

private theorem monotoneFamily {α β : Type} [DecidableEq β] (T : α → Finset β)
    {P Q : Finset α} (sub : P ⊆ Q) : P.biUnion T ⊆ Q.biUnion T := by
  intro p hp
  obtain ⟨i,ip,hit⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨i,sub ip,hit⟩

theorem weakLabelPenalty (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool)
    {s} (sf : s ∈ freeFor K f c) {t : Nat} (weak : (clients K f c s).card ≤ t) :
    (core K.A K.B c).card + 3 * (pureSigns K f (!c)).card + 9 ≤ 3 * (core K.A K.B (!c)).card + t := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  let T := clients K f c
  have sub : P ⊆ insert s (F.erase s ∪ U) := by
    intro i hi
    obtain ⟨iu,_⟩ := Finset.mem_filter.mp hi
    by_cases eq : i = s
    · exact Finset.mem_insert.mpr (.inl eq)
    · apply Finset.mem_insert_of_mem
      exact (Finset.mem_union.mp iu).elim (fun jf => Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,jf⟩)) (Finset.mem_union_right _)
  have lift := monotoneFamily T sub
  have cover := (routedCover K ho pref c).trans lift
  have count := Finset.card_le_card cover
  rw [Finset.biUnion_insert] at count
  have union := Finset.card_union_le (T s) ((F.erase s ∪ U).biUnion T)
  have cap := Finset.card_biUnion_le_card_mul (F.erase s ∪ U) T 3 (fun j _ => clientsCapacity K ho c j)
  have parts := freePartition K f c
  have all : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have tags := taggedCount ho (!c)
  have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have extra : U.card ≤ (core K.A K.B (!c) \ tagged f (!c)).card := Finset.card_image_le
  have cost := Finset.card_union_le (F.erase s) U
  have er := Finset.card_erase_add_one (show s ∈ F from sf)
  change F.card + _ = _ at parts
  change (T s).card ≤ t at weak
  omega

theorem largePenalties (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (4 * (freeFor K f c).card + 1 < (core K.A K.B c).card →
      (core K.A K.B c).card + 3 * (pureSigns K f (!c)).card + 8 ≤ 3 * (core K.A K.B (!c)).card) ∧
    (5 * (freeFor K f c).card + 1 < (core K.A K.B c).card →
      (core K.A K.B c).card + 3 * (pureSigns K f (!c)).card + 9 ≤ 3 * (core K.A K.B (!c)).card) := by
  classical
  let F := freeFor K f c
  have inc := Finset.card_le_card (coreInFree K ho c)
  constructor
  · intro large
    obtain ⟨s,hs,le⟩ : ∃ s ∈ F, (clients K f c s).card ≤ 1 := by
      by_contra! many
      have b := inc.trans (twoClientUnionSize K f c F many)
      exact Nat.not_lt_of_ge b large
    have b := weakLabelPenalty K ho pref c hs le
    omega
  · intro large
    obtain ⟨s,hs,no⟩ : ∃ s ∈ F, ¬inOnePencilWithException K c s := by
      by_contra! all
      exact Nat.not_lt_of_ge (inc.trans (pencilUnionSize K c F all)) large
    have empty : clients K f c s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have r : routes K f c s p := (Finset.mem_filter.mp hp).2
      obtain ⟨y,yc,_,sub⟩ := r.2
      apply no
      refine ⟨p,y,yc,?_⟩
      intro q hq
      by_cases eq : q = p
      · exact Finset.mem_insert.mpr (.inl eq)
      · exact Finset.mem_insert_of_mem (sub (Finset.mem_erase.mpr ⟨eq,hq⟩))
    exact (by simpa only [Nat.add_zero] using weakLabelPenalty K ho pref c hs (t := 0) (by simp [empty]))

end Cached8101.Split
#print axioms Cached8101.Split.largePenalties
