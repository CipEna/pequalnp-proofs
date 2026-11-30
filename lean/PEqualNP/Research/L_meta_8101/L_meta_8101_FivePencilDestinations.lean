import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedAfterSevenSquare
namespace Cached8101
open SixCore (core coreMem taggedInCore samePencilsMeet)

def inOnePencilWithException (K : Candidate) (c : Bool) (s : OperandId 20) : Prop :=
  ∃ p y : V, color y = !c ∧ sector K c s ⊆ insert p (near y)

noncomputable def pencilDestinations (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  @Finset.filter _ (inOnePencilWithException K c) (Classical.decPred _) (freeFor K f c ∪ unpairedCoreSigns K f c)

theorem localizedOwnerDestination (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p y} (pc : color p = c) (yc : color y = !c) (target : y ∈ vertices K.A K.B (f p)) :
    ∃ s ∈ pencilDestinations K f c, p ∈ sector K c s ∧ (sector K c s).erase p ⊆ near y := by
  classical
  have opp : color y ≠ color p := by rw [yc,pc]; exact negFlip _
  obtain ⟨s,sp,dis,loc⟩ := backup K.disjoint K.width K.covers p {y} (by simpa using opp)
  have ps := mem_positions.mp sp
  have nf : s ≠ f p := fun e => Finset.disjoint_left.mp dis (e ▸ target) (Finset.mem_singleton_self _)
  have sub : (sector K c s).erase p ⊆ near y := by
    intro t ht
    obtain ⟨tp,ts⟩ := Finset.mem_erase.mp ht
    obtain ⟨hit,tc⟩ := Finset.mem_inter.mp ts
    obtain ⟨u,uh,a⟩ := loc t hit ((mem_sameColor.mp tc).trans pc.symm) tp
    exact near_mem.mpr ((Finset.mem_singleton.mp uh) ▸ a.symm)
  have shape : inOnePencilWithException K c s := by
    refine ⟨p,y,yc,?_⟩
    intro z hz
    by_cases eq : z = p
    · exact Finset.mem_insert.mpr (.inl eq)
    · exact Finset.mem_insert_of_mem (sub (Finset.mem_erase.mpr ⟨eq,hz⟩))
  exact ⟨s,Finset.mem_filter.mpr ⟨backupSignDestination K ho pref pc ps nf,shape⟩,
    Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr pc⟩,sub⟩

theorem coreNeedsPencilDestinations (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    core K.A K.B c ⊆ (pencilDestinations K f c).biUnion (sector K c) := by
  have found (p : V) (hp : p ∈ core K.A K.B c) : ∃ s ∈ pencilDestinations K f c, p ∈ sector K c s := by
    obtain ⟨y,yt,diff⟩ := otherOnOwned (c := c) (p := p) ho hp
    obtain ⟨s,hs,ps,_⟩ := localizedOwnerDestination K (f := f) ho pref (c := c) (p := p) (y := y) (coreMem.mp hp).1 (boolOpposite (Ne.symm diff)) yt
    exact ⟨s,hs,ps⟩
  exact coverByMembership (T := core K.A K.B c) (U := pencilDestinations K f c) (L := sector K c) found

theorem tagsNeedPencilDestinations (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    tagged f c ⊆ (pencilDestinations K f c).biUnion (localizedTags K f c) := by
  have found (p : V) (hp : p ∈ tagged f c) : ∃ s ∈ pencilDestinations K f c, p ∈ localizedTags K f c s := by
    obtain ⟨y,yc,yp,_⟩ := tagPartner (c := c) (p := p) ho hp
    obtain ⟨s,hs,ps,sub⟩ := localizedOwnerDestination K (f := f) ho pref (c := c) (p := p) (y := y) (mem_sameColor.mp (Finset.mem_filter.mp hp).1)
      yc (yp ▸ (ho y).1)
    exact ⟨s,hs,(localizedMem (K := K) (f := f) (c := c) (i := s) (p := p)).mpr ⟨hp,ps,y,yp,sub⟩⟩
  exact coverByMembership (T := tagged f c) (U := pencilDestinations K f c) (L := localizedTags K f c) found

theorem pencilUnionSize (K : Candidate) (c : Bool) (X : Finset (OperandId 20))
    (good : ∀ s ∈ X, inOnePencilWithException K c s) :
    (X.biUnion (sector K c)).card ≤ 5 * X.card + 1 := by
  classical
  let point (i : X) := (good i.val i.property).choose
  let center (i : X) := (good i.val i.property).choose_spec.choose
  have spec (i : X) : color (center i) = !c ∧ sector K c i.val ⊆ insert (point i) (near (center i)) :=
    (good i.val i.property).choose_spec.choose_spec
  let Z := Finset.univ.image center
  let E := Finset.univ.image point
  have zon : Z ⊆ sameColor (!c) := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem_sameColor.mpr (spec i).1
  have pencils := SixCore.unionSize Z zon
  have sub : X.biUnion (sector K c) ⊆ E ∪ Z.biUnion near := by
    intro p hp
    obtain ⟨i,ix,pi⟩ := Finset.mem_biUnion.mp hp
    let z : X := ⟨i,ix⟩
    rcases Finset.mem_insert.mp ((spec z).2 pi) with eq|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,eq.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨center z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,h⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have ce : E.card ≤ X.card := Finset.card_image_le.trans_eq (by simp)
  have cz : Z.card ≤ X.card := Finset.card_image_le.trans_eq (by simp)
  omega

theorem smallOppositePencilBound (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) {k : Nat} (small : (core K.A K.B (!c)).card = 5+k) (one : 2 ≤ k) (few : k ≤ 3) :
    (core K.A K.B c).card ≤ 5*k+4 := by
  classical
  by_contra! large
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have tags := (taggedCount ho (!c)).trans five
  have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have uw : U.card ≤ k := Finset.card_image_le.trans (by omega)
  have missing : ∃ s ∈ F, ¬inOnePencilWithException K c s := by
    by_contra! all
    have le := (Finset.card_le_card (coreInFree K ho c)).trans (pencilUnionSize K c F all)
    omega
  obtain ⟨s,sf,no⟩ := missing
  have sub : P ⊆ (F.erase s) ∪ U := by
    intro j hj
    obtain ⟨dest,good⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_union.mp dest with f|u
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => no (e ▸ good),f⟩)
    · exact Finset.mem_union_right _ u
  have size : P.card ≤ 1+k := by
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have er := Finset.card_erase_add_one sf
    omega
  obtain ⟨j,jp,two⟩ : ∃ j ∈ P, 2 ≤ (localizedTags K f c j).card := by
    by_contra! one
    have t := Finset.card_biUnion_le_card_mul P (localizedTags K f c) 1 (fun i hi => by have := one i hi; omega)
    have tag := Finset.card_le_card (tagsNeedPencilDestinations K ho pref c)
    have count := (taggedCount ho c).trans five
    change (tagged f c).card ≤ (P.biUnion (localizedTags K f c)).card at tag
    omega
  have three := twoTagsBoundSector K ho two
  have erased := Finset.card_erase_add_one jp
  have others := pencilUnionSize K c (P.erase j) (fun u hu =>
    (Finset.mem_filter.mp ((Finset.mem_erase.mp hu).2 : u ∈ pencilDestinations K f c)).2)
  have cover := Finset.card_le_card (coreNeedsPencilDestinations K ho pref c)
  change (core K.A K.B c).card ≤ (P.biUnion (sector K c)).card at cover
  have restore : P.biUnion (sector K c) = sector K c j ∪ (P.erase j).biUnion (sector K c) := by
    conv_lhs => rw [← Finset.insert_erase jp,Finset.biUnion_insert]
  rw [restore] at cover
  have cap := Finset.card_union_le (sector K c j) ((P.erase j).biUnion (sector K c))
  omega

end Cached8101
#print axioms Cached8101.smallOppositePencilBound
