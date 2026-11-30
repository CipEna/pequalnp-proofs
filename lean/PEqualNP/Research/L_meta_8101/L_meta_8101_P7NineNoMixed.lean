import PEqualNP.Research.L_meta_8101.L_meta_8101_P7LowMatePacking
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7NineStrict
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 600000
theorem nineCleanImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (eq : edges (core K.A K.B c) (core K.A K.B (!c))=10)
    (k : (paired f).card=9) (none : mixed K f c=∅) (few : (pureSigns K f c).card≤3) : False := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let D:=B.filter fun y => degree A y=2
  let T:=B \ D
  have ap : A⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have full : tagged f (!c)=B := Finset.eq_of_subset_of_card_le (taggedInCore ho pref _) (by rw [taggedCount ho,k]; exact b.le)
  have all : cleanTags K f c=tagged f c := by
    have z : core K.A K.B (!c) \ tagged f (!c)=∅ := by rw [full]; exact Finset.sdiff_self _
    simp only [cleanTags,lost,none,z,Finset.biUnion_empty,Finset.union_empty,Finset.sdiff_empty]
  have hist := nineTenHistogram ap bp a b eq
  have d : D.card≤2 := by
    change frequency A B 2≤2
    rcases hist with h|h
    · exact h.2.2.1.le.trans (by decide)
    · exact h.2.2.1.le
  have ss : T.card=9-D.card := by dsimp only [T]; rw [Finset.card_sdiff_of_subset (show D⊆B from Finset.filter_subset _ _),b]
  change A.card=9 at a; change B.card=9 at b; change edges A B=10 at eq
  have max (y) (ym : y∈B) : degree A y≤2 := by
    have test : ∀d : Fin 6,admissibleDegree 9 9 10 d.val=true → d.val≤2 := by decide
    exact test ⟨_,Nat.lt_succ_of_le (maxDegree A y)⟩ (by simpa only [a,b,eq] using selectedDegree ap bp ym)
  have mate (y : ↥T) : ∃p∈tagged f c,f p=f y := by
    have yt : y.val∈tagged f (!c) := full ▸ (Finset.mem_sdiff.mp y.property).1
    obtain ⟨p,pc,py,_⟩ := tagPartner ho yt
    exact ⟨p,Finset.mem_filter.mpr ⟨mem_sameColor.mpr (by simpa only [Bool.not_not] using pc),py ▸ (Finset.mem_filter.mp yt).2⟩,py⟩
  choose m mt matchSign using mate
  have yc (y : ↥T) : color y.val=(!c) := (coreMem.mp (Finset.mem_sdiff.mp y.property).1).1
  let img (y : ↥T) : ↥(lowTags K f c) := ⟨m y,Finset.mem_filter.mpr ⟨all ▸ mt y,y.val,yc y,(matchSign y).symm,by
    have yb := (Finset.mem_sdiff.mp y.property).1
    have up := max y.val yb
    have nd : degree A y.val≠2 := fun h => (Finset.mem_sdiff.mp y.property).2 (Finset.mem_filter.mpr ⟨yb,h⟩)
    change degree A y.val≤1; omega⟩⟩
  have inj : Function.Injective img := by
    intro x y h
    have same : m x=m y := congrArg Subtype.val h
    exact Subtype.ext (sameOwnerInjective ho ((yc x).trans (yc y).symm) ((matchSign x).symm.trans ((congrArg f same).trans (matchSign y))))
  have cap := lowMateCap K ho pref few
  have h := Fintype.card_le_of_injective img inj
  simp only [Fintype.card_coe] at h
  omega

theorem noMixedEleven (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (k : (paired f).card=9) (none : mixed K f c=∅) :
    11≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  have ten := nineStrict K ho pref a b
  by_contra! short
  have e : edges (core K.A K.B c) (core K.A K.B (!c))=10 := by omega
  have parts := Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=c))
  change (mixed K f c).card+(pureSigns K f c).card=(freeFor K f c).card at parts
  rw [none,Finset.card_empty] at parts
  have split := freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  by_cases few : (pureSigns K f c).card≤3
  · exact nineCleanImpossible K ho pref a b e k none few
  · have other : mixed K f (!c)=∅ := (mixed_swap K f c).trans none
    apply nineCleanImpossible K ho pref (c:=!c) b (by simpa only [Bool.not_not] using a) _ k other (by omega)
    simpa only [Bool.not_not] using (symmetric _ _).trans e
end Cached8101.Cross
#print axioms Cached8101.Cross.noMixedEleven

