import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ClearEnergy
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9DualProfile
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices
set_option maxHeartbeats 700000
/-- With one usable label, every clear vertex sees all tagged partners, except possibly its own. -/
theorem Palette.oneClear {A T B M} (D : Palette 1 A T B M) {q}
    (qa : q∈A) (clear : ∀u∈B \ M,q∉near u) : T.card≤degree B q+1 := by
  classical
  let E:=T.erase q
  have sub : E.image D.mate⊆B.filter (fun m => m∈near q) := by
    intro y ym; obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
    obtain ⟨ne,pt⟩:=Finset.mem_erase.mp pm
    exact Finset.mem_filter.mpr ⟨D.tagB (D.mates _ pt),near_mem.mpr (near_mem.mp (D.out p pt q qa clear (Subsingleton.elim ..) ne.symm)).symm⟩
  have le:=Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (D.unique.mono (Finset.erase_subset _ _))] at le
  change (T.erase q).card≤degree B q at le
  rw [Finset.card_erase_eq_ite] at le
  split at le <;> omega

theorem needTwoLabels (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    {r d : Nat} (row : ∀p∈core K.A K.B c,degree (core K.A K.B (!c)) p≤r)
    (col : ∀m∈core K.A K.B (!c),degree (core K.A K.B c) m≤d)
    (wide : r+1<(paired f).card)
    (many : (unpairedVertices K f c).card*d<(core K.A K.B c).card) : 2≤(liveLabels K f c).card := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let Z:=unpairedVertices K f c
  have cost:=missedCost A Z
  have e:=Finset.sum_le_sum (s:=Z) (fun m zm => col m (Finset.mem_sdiff.mp zm).1)
  rw [Finset.sum_const,smul_eq_mul] at e
  change edges A Z≤Z.card*d at e
  change Z.card*d<A.card at many
  have nz : 0<(clearOf A Z).card:=by omega
  obtain ⟨q,qm⟩:=Finset.card_pos.mp nz
  obtain ⟨qa,fresh⟩:=Finset.mem_sdiff.mp qm
  by_contra! small
  obtain ⟨D⟩:=actualPalette (n:=1) (by decide) K ho pref c (by omega)
  have h:=D.oneClear qa (fun u um qu => fresh (Finset.mem_biUnion.mpr ⟨u,um,qu⟩))
  rw [taggedCount ho] at h
  have lim:=row q qa; omega

theorem sixThirteenPure (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) (k : (paired f).card=6) :
    (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧ mixed K f c=∅ := by
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have row (x) (xm : x∈A) : degree B x≤3 := by
    have h:=selectedDegree bp (by simpa only [Bool.not_not] using ap) xm
    rw [symmetric B A,e,b,a] at h
    exact (by decide : ∀i : Fin 6,admissibleDegree 10 9 13 i.val=true → i.val≤3)
      ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ h
  have col:=(thirteenProfile ap bp a b e).inside
  have us:=unpairedSize K ho pref c
  have vs:=unpairedSize K ho pref (!c); simp only [Bool.not_not] at vs
  have p:= needTwoLabels K ho pref row col (by omega) (by omega)
  have q:= needTwoLabels K ho pref (c:=!c) (r:=2) (d:=3)
    (by simpa only [Bool.not_not] using col) (by simpa only [Bool.not_not] using row) (by omega) (by omega)
  have l:=thirteenLabels K ho pref a b e
  have parts:=partsCount K ho c
  have pos (c) : 0<(pureSigns K f c).card := by
    obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f c).card by rw [taggedCount ho,k]; decide)
    obtain ⟨s,sm,_⟩:=corePureSign K ho (taggedInCore ho pref _ xt)
    exact Finset.card_pos.mpr ⟨s,sm⟩
  have lt:=pos c; have rt:=pos (!c)
  have h:=thirteenOtherUnique K ho pref a b e
  change (pureSigns K f (!c)).card=1 → _ at h
  exact ⟨by omega,by omega,Finset.card_eq_zero.mp (by omega)⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.sixThirteenPure
