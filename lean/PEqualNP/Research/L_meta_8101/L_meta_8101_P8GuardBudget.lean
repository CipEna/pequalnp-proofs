import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Charge
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 550000

noncomputable def guarded (f : V→OperandId 20) (c : Bool) (Z : Finset V) :=
  tagged f c \ Z.biUnion near

theorem guardMiss {f : V→OperandId 20} {c Z} {q : V} (h : q∈guarded f c Z) :
    ∀y∈Z,q∉near y := fun y ym qu => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨y,ym,qu⟩)

theorem guardLoss {f : V→OperandId 20} {c} (Z : Finset V) :
    (tagged f c).card≤(guarded f c Z).card+edges (tagged f c) Z := by
  let T:=tagged f c
  have part := Finset.card_sdiff_add_card_inter T (Z.biUnion near)
  have sub : T ∩ Z.biUnion near⊆Z.biUnion (fun y => near y ∩ T) := by
    intro q h
    obtain ⟨qt,n⟩ := Finset.mem_inter.mp h
    obtain ⟨y,ym,qn⟩ := Finset.mem_biUnion.mp n
    exact Finset.mem_biUnion.mpr ⟨y,ym,Finset.mem_inter.mpr ⟨qn,qt⟩⟩
  have h := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  simp only [intersections] at h
  change _≤edges T Z at h
  change (guarded f c Z).card+_=T.card at part
  change T.card≤(guarded f c Z).card+edges T Z
  omega

noncomputable def unpairedVertices (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  core K.A K.B (!c) \ tagged f (!c)

theorem unpairedSize (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) :
    (unpairedVertices K f c).card+(paired f).card=(core K.A K.B (!c)).card := by
  rw [←taggedCount ho (!c)]
  exact Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))

theorem partsCount (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (c) :
    (pureSigns K f c).card+(pureSigns K f (!c)).card+(mixed K f c).card+2=(paired f).card := by
  have a := Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=c))
  change (mixed K f c).card+(pureSigns K f c).card=(freeFor K f c).card at a
  have b := freePartition K f c
  have e : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  omega

theorem guardPacking (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c Z}
    (opp : Z⊆sameColor (!c)) (owners : unpairedVertices K f c⊆Z)
    (mix : ∀s∈mixed K f c, ¬Disjoint (vertices K.A K.B s) Z) :
    Nonempty (Packing (guarded f c Z) (tagged f (!c)) (pureSigns K f c)) :=
  actualPacking K ho pref Finset.sdiff_subset opp (fun _ h => guardMiss h)
    (eligiblePure K ho owners mix)

theorem noMixedPacking (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (none : mixed K f c=∅) :
    Nonempty (Packing (guarded f c (unpairedVertices K f c)) (tagged f (!c)) (pureSigns K f c)) :=
  guardPacking K ho pref
    (fun _ um => mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp um).1).1)
    (Finset.Subset.refl _) (fun _ sm => (Finset.notMem_empty _ (none ▸ sm)).elim)

def thin (A B : Finset V) : Prop :=
  (B.filter (fun y => 2≤degree A y)).card≤2 ∨ (A.filter (fun x => 2≤degree B x)).card≤2

theorem thinSwap {A B : Finset V} (h : thin A B) : thin B A := Or.symm h

theorem guardThinCap (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (none : mixed K f c=∅) (sparse : thin (core K.A K.B c) (core K.A K.B (!c))) :
    (paired f).card≤2*(pureSigns K f c).card+edges (core K.A K.B c) (unpairedVertices K f c) := by
  obtain ⟨D⟩ := noMixedPacking K ho pref none
  have cap:=D.thinBound (Finset.sdiff_subset.trans (taggedInCore ho pref c)) (taggedInCore ho pref (!c)) sparse
  have loss:=guardLoss (f:=f) (c:=c) (unpairedVertices K f c)
  have e:=edgesMono (taggedInCore ho pref c) (Finset.Subset.refl (unpairedVertices K f c))
  rw [taggedCount ho] at loss
  omega

theorem fullTagPacking (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (full : (core K.A K.B (!c)).card=(paired f).card) (none : mixed K f c=∅) :
    Nonempty (Packing (tagged f c) (tagged f (!c)) (pureSigns K f c)) := by
  have us:=unpairedSize K ho pref c
  have emp:=Finset.card_eq_zero.mp (show (unpairedVertices K f c).card=0 by omega)
  simpa only [emp,guarded,Finset.biUnion_empty,Finset.sdiff_empty] using noMixedPacking K ho pref none
end Cached8101.Cross
#print axioms Cached8101.Cross.guardPacking
#print axioms Cached8101.Cross.guardThinCap
#print axioms Cached8101.Cross.fullTagPacking
