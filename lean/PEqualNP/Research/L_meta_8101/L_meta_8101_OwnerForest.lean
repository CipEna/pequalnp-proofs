import PEqualNP.Research.L_meta_8101.L_meta_8101_TightOwnerSet
import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveOwnerExchange
import PEqualNP.Research.L_meta_8101.L_meta_8101_NineBackups
namespace Cached8101.Matching
open SixCore (core coreMem)
attribute [local irreducible] core eligible vertices gap

/-- Every nonempty subset of the witness spans fewer eligible signs than
vertices. Together with the two-endpoint theorem, this is the forest bound. -/
theorem forestBound (K : Candidate) {k S} (tight : TightSet K k S) (T : Finset V)
    (ts : T ⊆ S) (live : T.Nonempty) :
    ((S.biUnion (eligible K)).filter fun i => vertices K.A K.B i ⊆ T).card < T.card := by
  classical
  let N := S.biUnion (eligible K)
  let R := S \ T
  let E := N.filter fun i => vertices K.A K.B i ⊆ T
  obtain ⟨p,pt⟩ := live
  have rs : R ⊂ S := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
    ⟨p,ts pt,fun pr => (Finset.mem_sdiff.mp pr).2 pt⟩
  have small := tight.shrink R rs
  rw [gap] at small
  have eq : R.biUnion (eligible K) = N \ E := by
    ext i
    constructor
    · intro mem
      obtain ⟨v,vr,vi⟩ := Finset.mem_biUnion.mp mem
      obtain ⟨vs,out⟩ := Finset.mem_sdiff.mp vr
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v,vs,vi⟩,fun ei => out ((Finset.mem_filter.mp ei).2 (memEligible.mp vi).1.1)⟩
    · intro mh
      obtain ⟨nh,notE⟩ := Finset.mem_sdiff.mp mh
      obtain ⟨v,vs,vi⟩ := Finset.mem_biUnion.mp nh
      obtain ⟨w,ws,_,wi,_,pair⟩ := tight.closed v vs i vi
      by_cases vt : v ∈ T
      · have wt : w ∉ T := fun wt => notE (Finset.mem_filter.mpr ⟨nh,pair ▸ Finset.insert_subset vt (Finset.singleton_subset_iff.mpr wt)⟩)
        exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_sdiff.mpr ⟨ws,wt⟩,wi⟩
      · exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_sdiff.mpr ⟨vs,vt⟩,vi⟩
  rw [eq] at small
  have es : E ⊆ N := Finset.filter_subset _ _
  have edges := Finset.card_sdiff_add_card_eq_card es
  have verts : R.card + T.card = S.card := Finset.card_sdiff_add_card_eq_card ts
  have size : N.card+k=S.card := tight.size
  change E.card < T.card; omega

/-- All eligible labels of a minimal witness are actually selected, and both
owners of a shared label are in the witness. -/
theorem usedInside (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : TightSet K (paired f).card S) :
    S.image f = S.biUnion (eligible K) := by
  classical
  let R := Finset.univ \ S
  have sub : S.image f ⊆ S.biUnion (eligible K) := by
    intro i mem
    obtain ⟨p,ps,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_biUnion.mpr ⟨p,ps,memEligible.mpr ⟨ho p,pref p⟩⟩
  have full : Finset.univ.image f ⊆ S.image f ∪ R.image f := by
    intro i mem
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp mem
    by_cases ps : p ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,ps,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ps⟩,rfl⟩)
  have cover := (Finset.card_le_card full).trans (Finset.card_union_le _ _)
  have image : (R.image f).card ≤ R.card := Finset.card_image_le
  have rem : R.card + S.card = 42 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have n := supportsCount ho
  have sz := tight.size
  exact Finset.eq_of_subset_of_card_le sub (by omega)

theorem internalBackups (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : TightSet K (paired f).card S) {p} (ps : p ∈ S) :
    ((backupsOf K f (color p) p ∩ S).image f) = (eligible K p).erase (f p) := by
  classical
  have used := usedInside K ho pref tight
  have valid (w) : f w ∈ eligible K w := memEligible.mpr ⟨ho w,pref w⟩
  ext i
  constructor
  · intro mh
    obtain ⟨w,wh,rfl⟩ := Finset.mem_image.mp mh
    obtain ⟨bw,ws⟩ := Finset.mem_inter.mp wh
    obtain ⟨wu,hit⟩ := Finset.mem_filter.mp bw
    obtain ⟨wc,wt⟩ := Finset.mem_sdiff.mp wu
    have col := (coreMem.mp wc).1
    have diff : w ≠ p := fun eq => negFlip (color p) (col.symm.trans (congrArg color eq))
    obtain ⟨v,_,_,vi,_,pair⟩ := tight.closed w ws (f w) (valid w)
    have pv : p = v := Finset.mem_singleton.mp ((Finset.mem_insert.mp (pair ▸ hit)).resolve_left (Ne.symm diff))
    have ne : f w ≠ f p := by
      intro same
      apply wt
      refine Finset.mem_filter.mpr ⟨mem_sameColor.mpr col,(pairedOnColors (color p)).mpr ⟨?_,?_⟩⟩
      · exact Finset.mem_image.mpr ⟨p,mem_sameColor.mpr rfl,same.symm⟩
      · exact Finset.mem_image.mpr ⟨w,mem_sameColor.mpr col,rfl⟩
    exact Finset.mem_erase.mpr ⟨ne,pv ▸ vi⟩
  · intro mh
    obtain ⟨nf,pi⟩ := Finset.mem_erase.mp mh
    have ii : i ∈ S.image f := used ▸ Finset.mem_biUnion.mpr ⟨p,ps,pi⟩
    obtain ⟨w,ws,wi⟩ := Finset.mem_image.mp ii
    have wp : w ≠ p := fun eq => nf ((eq ▸ wi).symm)
    have ow : Owns K.A K.B w i := wi ▸ ho w
    have op := (memEligible.mp pi).1
    have cd : color p ≠ color w := fun eq => wp (op.2 w ow.1 eq.symm)
    have col := boolOpposite cd
    have notTag : w ∉ tagged f (!(color p)) := by
      intro wt
      obtain ⟨z,zc,zf,_⟩ := tagPartner ho wt
      simp only [Bool.not_not] at zc
      have os : Owns K.A K.B z i := (zf.trans wi) ▸ ho z
      have zp := op.2 z os.1 zc
      exact nf ((zp ▸ (zf.trans wi)).symm)
    have wd : w ∈ core K.A K.B (!(color p)) := col ▸ tight.inCore w ws
    exact Finset.mem_image.mpr ⟨w,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨wd,notTag⟩,wi ▸ op.1⟩,ws⟩,wi⟩

theorem leafExternal (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : TightSet K (paired f).card S) {p} (pl : p ∈ leaves K S) :
    Disjoint (backupsOf K f (color p) p) S := by
  classical
  obtain ⟨ps,one⟩ := Finset.mem_filter.mp pl
  have eq := internalBackups K ho pref tight ps
  have used : f p ∈ eligible K p := memEligible.mpr ⟨ho p,pref p⟩
  apply Finset.disjoint_left.mpr
  intro w wb ws
  have er : f w ∈ (eligible K p).erase (f p) := eq ▸ Finset.mem_image.mpr ⟨w,Finset.mem_inter.mpr ⟨wb,ws⟩,rfl⟩
  obtain ⟨ne,wi⟩ := Finset.mem_erase.mp er
  exact ne (Finset.card_le_one.mp one.le _ wi _ used)

end Cached8101.Matching
#print axioms Cached8101.Matching.forestBound
#print axioms Cached8101.Matching.leafExternal

