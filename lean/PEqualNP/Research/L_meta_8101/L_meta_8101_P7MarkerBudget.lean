import PEqualNP.Research.L_meta_8101.L_meta_8101_P7TaggedCross
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices
noncomputable def mixed (K : Candidate) (f : V→OperandId 20) (c : Bool) := freeFor K f c \ pureSigns K f c
attribute [local irreducible] pureSigns unusedSigns
set_option maxHeartbeats 1200000
theorem mixed_swap (K : Candidate) (f : V→OperandId 20) (c : Bool) : mixed K f (!c)=mixed K f c := by
  ext s
  simp only [mixed,freeFor,Finset.mem_sdiff,Bool.not_not]
  exact ⟨fun ⟨⟨u,a⟩,b⟩ => ⟨⟨u,b⟩,a⟩,fun ⟨⟨u,a⟩,b⟩ => ⟨⟨u,b⟩,a⟩⟩

structure PencilCaps (K : Candidate) (c : Bool) : Prop where
  small : (core K.A K.B c).card=9
  matched : ∀y∈core K.A K.B (!c), degree (core K.A K.B c) y=1
  upper : ∀y, color y=(!c) → degree (core K.A K.B c) y≤3
noncomputable def held (K : Candidate) (c) (s : OperandId 20) := core K.A K.B c ∩ vertices K.A K.B s
noncomputable def marker (K : Candidate) (c) (s : OperandId 20) := if (held K c s).card≤(omissions K c s).card then held K c s else omissions K c s
noncomputable def mixCost (K : Candidate) (f : V→OperandId 20) (c) := ∑s∈mixed K f c,(marker K c s).card
theorem markerBounds (K : Candidate) (c) (s) :
    (marker K c s).card≤(held K c s).card ∧ (marker K c s).card≤(omissions K c s).card := by
  unfold marker; split <;> omega
theorem pencilOfMember (K : Candidate) {c s y} (yc : color y=(!c)) (ys : y∈vertices K.A K.B s) :
    omissions K c s⊆near y ∩ core K.A K.B c :=
  fun _ h => Finset.mem_inter.mpr ⟨omissionPencil yc ys h,(Finset.mem_filter.mp h).1⟩
theorem markerTrade (K : Candidate) {f : V→OperandId 20} {c}
    (h : PencilCaps K c) (h' : PencilCaps K (!c)) {s} (sm : s∈mixed K f c) :
    (marker K c s).card+(marker K (!c) s).card≤3 := by
  classical
  have oneSide {d} (cap : PencilCaps K d) (ms : s∈mixed K f d) :
      (marker K d s).card≤3 ∧ (2≤(marker K d s).card → (marker K (!d) s).card=0) := by
    have pair : s∈freeFor K f d ∧ s∉pureSigns K f d := Finset.mem_sdiff.mp ms
    obtain ⟨sf,np⟩ := pair
    have mo := (markerBounds K d s).2
    constructor
    · by_cases ex : (omissions K d s).Nonempty
      · obtain ⟨y,ys,_⟩ := oneOmitPencil K (Finset.mem_sdiff.mp sf).1 np ex
        obtain ⟨yv,yc⟩ := Finset.mem_inter.mp ys
        have cc : color y=(!d) := mem_sameColor.mp yc
        exact mo.trans ((Finset.card_le_card (pencilOfMember K cc yv)).trans ((intersections _ _).le.trans (cap.upper y cc)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp ex,Finset.card_empty] at mo; omega
    · intro big
      have empty : held K (!d) s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro y ym
        obtain ⟨yd,ys⟩ := Finset.mem_inter.mp ym
        have lim := (Finset.card_le_card (pencilOfMember K (c:=d) (s:=s) (y:=y) (coreMem.mp yd).1 ys)).trans ((intersections _ _).le.trans (cap.matched y yd).le)
        omega)
      have mh := (markerBounds K (!d) s).1
      rw [empty,Finset.card_empty] at mh; omega
  have l := oneSide h sm
  have r := oneSide h' (by rw [mixed_swap K f c]; exact sm)
  simp only [Bool.not_not] at r
  omega
theorem globalTrade (K : Candidate) {f : V→OperandId 20} {c} (h : PencilCaps K c) (h' : PencilCaps K (!c)) :
    mixCost K f c+mixCost K f (!c)≤3*(mixed K f c).card := by
  have z := Finset.sum_le_sum (s:=mixed K f c) (fun s sm => markerTrade K h h' sm)
  simpa only [mixCost,mixed_swap K f c,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_comm 3] using z

noncomputable def lost (K : Candidate) (f : V→OperandId 20) (c) :=
  (mixed K f c).biUnion (marker K c) ∪ (core K.A K.B (!c) \ tagged f (!c)).biUnion (fun u => near u ∩ core K.A K.B c)
noncomputable def clean (K : Candidate) (f : V→OperandId 20) (c) := core K.A K.B c \ lost K f c
noncomputable def cleanTags (K : Candidate) (f : V→OperandId 20) (c) := tagged f c \ lost K f c
theorem losses (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (caps : PencilCaps K c) (oppSize : (core K.A K.B (!c)).card=9) :
    9≤(clean K f c).card+(9-(paired f).card)+mixCost K f c ∧
    (paired f).card≤(cleanTags K f c).card+(9-(paired f).card)+mixCost K f c := by
  classical
  let U := core K.A K.B (!c) \ tagged f (!c)
  have count : U.card=9-(paired f).card := by dsimp only [U]; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref _),oppSize,taggedCount ho]
  have own := Finset.card_biUnion_le_card_mul U (fun u => near u ∩ core K.A K.B c) 1
    (fun u um => (intersections _ _).le.trans (caps.matched u (Finset.mem_sdiff.mp um).1).le)
  have max := Finset.card_union_le ((mixed K f c).biUnion (marker K c)) (U.biUnion fun u => near u ∩ core K.A K.B c)
  have mixedMax := Finset.card_biUnion_le (s:=mixed K f c) (t:=marker K c)
  change _≤mixCost K f c at mixedMax
  change (lost K f c).card≤_ at max
  have co := Finset.card_sdiff_add_card_inter (core K.A K.B c) (lost K f c)
  have tg := Finset.card_sdiff_add_card_inter (tagged f c) (lost K f c)
  have ci := Finset.card_le_card (Finset.inter_subset_right : core K.A K.B c ∩ lost K f c⊆lost K f c)
  have ti := Finset.card_le_card (Finset.inter_subset_right : tagged f c ∩ lost K f c⊆lost K f c)
  change (clean K f c).card+_=_ at co; change (cleanTags K f c).card+_=_ at tg
  have n := caps.small; have k := taggedCount ho c
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.globalTrade
#print axioms Cached8101.Cross.losses
