import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreePerBackup
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

theorem tenThinOwners (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (c : Bool) (om : Omissions K f c) (tags : 4 ≤ (tagged f c).card) (ten : 10 ≤ (core K.A K.B c).card)
    {p} (hp : p ∈ core K.A K.B c) : (sector K (!c) (f p)).card ≤ 1 := by
  classical
  obtain ⟨X,hx,width,_,omitOne⟩ := om p hp
  let D := core K.A K.B c
  let Z := X.biUnion near
  have cap := sevenFromBackups K ho pref c om tags hx width
  change (D ∩ Z).card ≤ 7 at cap
  have rem := Finset.card_sdiff_add_card_inter D Z
  have more : 1 < ((D \ Z).erase p).card := by
    change 10 ≤ D.card at ten
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  obtain ⟨q,qh,r,rh,qr⟩ := Finset.one_lt_card.mp more
  have belongs (v) (hv : v ∈ (D \ Z).erase p) : sector K (!c) (f p) ⊆ near v := by
    obtain ⟨vp,hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨vd,vs⟩ := Finset.mem_sdiff.mp hv
    have all := (omitOne v (Finset.mem_erase.mpr ⟨vp,vd⟩)).resolve_right (fun ⟨w,wx,vw,_⟩ => vs (Finset.mem_biUnion.mpr ⟨w,wx,vw⟩))
    intro y hy
    obtain ⟨hit,yc⟩ := Finset.mem_inter.mp hy
    exact near_mem.mpr (all y hit (mem_sameColor.mp yc))
  have sub : sector K (!c) (f p) ⊆ near q ∩ near r := fun y hy => Finset.mem_inter.mpr ⟨belongs q qh hy,belongs r rh hy⟩
  exact (Finset.card_le_card sub).trans (commonSmall q r qr)

theorem twelveForcesNine (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (large : 12 ≤ (core K.A K.B (!c)).card) :
    (core K.A K.B c).card ≤ 9 := by
  classical
  by_contra! ten
  obtain ⟨j,one⟩ := singletonFreeOfTwelve K ho pref five c large
  have om := omissions K ho pref one
  have tags := (taggedCount ho c).trans five
  obtain ⟨d,low⟩ := (asymmetricFiveBounds K ho pref five).2.1
  have eq : d = c := by
    by_contra ne
    rw [boolOpposite (Ne.symm ne)] at low
    omega
  rw [eq] at low
  let U := unpairedCoreSigns K f (!c)
  have rest := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  have count : U.card ≤ 6 := by
    have le : U.card ≤ (core K.A K.B c \ tagged f c).card := by
      simpa only [U,unpairedCoreSigns,Bool.not_not] using (Finset.card_image_le (s := core K.A K.B c \ tagged f c) (f := f))
    omega
  have each (s) (hs : s ∈ U) : (sector K (!c) s).card ≤ 1 := by
    change s ∈ (core K.A K.B (!(!c)) \ tagged f (!(!c))).image f at hs
    simp only [Bool.not_not] at hs
    obtain ⟨w,wu,rfl⟩ := Finset.mem_image.mp hs
    exact tenThinOwners K ho pref c om (by omega) ten (Finset.mem_sdiff.mp wu).1
  have un := Finset.card_biUnion_le_card_mul U (sector K (!c)) 1 each
  let D := core K.A K.B (!c)
  let B := ownedRegion K f (!c)
  change B.card ≤ U.card * 1 at un
  have rem := residualThree K ho pref five (!c) large
  change (D \ B).card ≤ 3 at rem
  have split := Finset.card_sdiff_add_card_inter D B
  have ix : (D ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  change 12 ≤ D.card at large
  omega

end Cached8101.Split
#print axioms Cached8101.Split.tenThinOwners
#print axioms Cached8101.Split.twelveForcesNine
