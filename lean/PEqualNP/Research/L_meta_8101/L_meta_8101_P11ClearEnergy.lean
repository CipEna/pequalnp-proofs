import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Local
namespace Cached8101.Cross.FreeRoute
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near vertices core
set_option maxHeartbeats 750000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {R : ProfileRoute K f c} (F : FreeRoute K f c R)

theorem erasedSum (I X : Finset V) : I.card*X.card≤(∑p∈I,(X.erase p).card)+min I.card X.card := by
  classical
  have each (p) (pi : p∈I) : X.card=(X.erase p).card+(if p∈X then 1 else 0):=by
    by_cases px : p∈X
    · simpa [px] using (Finset.card_erase_add_one px).symm
    · simp [px]
  have s:=Finset.sum_congr rfl each
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_boole] at s
  have sub : I.filter (fun p => p∈X)⊆X:=fun _ pm => (Finset.mem_filter.mp pm).2
  have a:=Finset.card_le_card sub; have b:=Finset.card_le_card (Finset.filter_subset (fun p => p∈X) I)
  exact s.le.trans (Nat.add_le_add_left (le_min b a) _)

theorem perGroup (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (s : OperandId 20) :
    F.t s*g K f c s-min (F.t s) (g K f c s)≤∑p∈F.group s,degree (tagged f c) (R.toPacking.mate p) ∧
    F.t s*b K f c s≤∑p∈F.group s,degree (fringe K f c) (R.toPacking.mate p) := by
  classical
  let I:=F.group s; let X:=G K f c s; let Y:=B K f c s
  have xt : X⊆tagged f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have yf : Y⊆fringe K f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have each (p) (pi : p∈I) :
      (X.erase p).card≤degree (tagged f c) (R.toPacking.mate p) ∧
      Y.card≤degree (fringe K f c) (R.toPacking.mate p):=by
    constructor
    · apply Finset.card_le_card; intro q qe; obtain ⟨ne,qx⟩:=Finset.mem_erase.mp qe
      exact Finset.mem_filter.mpr ⟨xt qx,F.forces ho pref pi (Finset.mem_union_left _ qx) ne⟩
    · apply Finset.card_le_card; intro q qy
      have ne : q≠p:=fun eq => (Finset.mem_sdiff.mp (yf qy)).2 (eq ▸ (Finset.mem_filter.mp pi).1)
      exact Finset.mem_filter.mpr ⟨yf qy,F.forces ho pref pi (Finset.mem_union_right _ qy) ne⟩
  have a:=Finset.sum_le_sum fun p pi => (each p pi).1
  have b:=Finset.sum_le_sum fun p pi => (each p pi).2
  rw [Finset.sum_const,smul_eq_mul] at b
  have cost:=erasedSum I X
  exact ⟨(Nat.sub_le_iff_le_add.mpr (by omega : I.card*X.card≤(∑p∈I,degree (tagged f c) (R.toPacking.mate p))+min I.card X.card)),b⟩

theorem totals (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    (∑s∈freeFor K f c,(F.t s*g K f c s-min (F.t s) (g K f c s)))≤edges (tagged f c) (tagged f (!c)) ∧
    (∑s∈freeFor K f c,F.t s*b K f c s)≤edges (fringe K f c) (tagged f (!c)) := by
  classical
  have total (Q : Finset V) : (∑s∈freeFor K f c,∑p∈F.group s,degree Q (R.toPacking.mate p))≤edges Q (tagged f (!c)):=by
    have map : (tagged f c : Set V).MapsTo F.label ↑(freeFor K f c):=fun p pt => F.labels p pt
    unfold group; rw [Finset.sum_fiberwise_of_maps_to map,←Finset.sum_image R.toPacking.unique]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates)
  exact ⟨(Finset.sum_le_sum (fun s _ => (F.perGroup ho pref s).1)).trans (total _),
    (Finset.sum_le_sum (fun s _ => (F.perGroup ho pref s).2)).trans (total _)⟩
end Cached8101.Cross.FreeRoute
#print axioms Cached8101.Cross.FreeRoute.totals

