import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TenNarrow
namespace Cached8101.Restricted
open SixCore (core)
attribute [local irreducible] core
theorem oneOrTwoNarrow (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=8) :
    let N := (activePool K f c).filter fun s => (sector K c s).card≤2
    1≤N.card ∧ N.card≤2 := by
  classical
  let R := activePool K f c
  let N := R.filter fun s => (sector K c s).card≤2
  obtain ⟨z,zm,zw⟩ := tenAlwaysNarrow K ho pref tight a b
  have pos : 0<N.card := Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨zm,zw⟩⟩
  refine ⟨pos,?_⟩
  obtain ⟨T⟩ := tenEightPool K ho pref tight a b
  let n (s) := (Split.clients K f c s).card
  let H := R.erase T.idle
  have dem : 10≤∑s∈R,n s := a ▸ (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c⊆R)).1
  have sub : N⊆H := by
    intro s sm
    obtain ⟨sr,thin⟩ := Finset.mem_filter.mp sm
    exact Finset.mem_erase.mpr ⟨fun eq => by have hi := T.width; rw [eq] at thin; omega,sr⟩
  have cap := incidenceCap N n 2 (fun s sm => (Finset.card_le_card
    (show Split.clients K f c s⊆sector K c s from fun _ pm => (Finset.mem_filter.mp pm).2.1)).trans (Finset.mem_filter.mp sm).2)
  have rest := incidenceCap (H \ N) n 3 (fun s _ => Split.clientsCapacity K ho c s)
  have all := Finset.sum_sdiff sub (f:=n)
  have count := Finset.card_sdiff_add_card_eq_card sub
  have erased := Finset.sum_erase_add R n T.member
  have size := Finset.card_erase_add_one (show T.idle∈R from T.member)
  have five : R.card=5 := T.five
  have idle : n T.idle=0 := T.empty
  change H.card+1=R.card at size
  change (∑s∈H,n s)+n T.idle=∑s∈R,n s at erased
  change N.card≤2
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.oneOrTwoNarrow
