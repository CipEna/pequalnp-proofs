import PEqualNP.Research.L_meta_8101.L_meta_8101_P8SixSparse
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ElevenClosure
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
theorem residualEleven (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=11) :
    ((paired f).card=7 ∨ (paired f).card=8) ∧
    (∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤2) ∧
    (liveLabels K f (!c)).card+4≤(paired f).card ∧
    ((pureSigns K f c).card=1 → (liveLabels K f (!c)).card+5≤(paired f).card) := by
  have k:=allAtLeastSix K ho pref
  have l:=Finset.card_le_card (taggedInCore ho pref c)
  rw [taggedCount ho c,a] at l
  have six := sixSparseImpossible K ho pref a b e
  have nine (h : (paired f).card=9) : False:=by have z:=fullyPairedAtLeastTwelve K ho pref a b h; omega
  have cap:=sparseCol K ho pref a b e
  have live:=sparseLiveLabels K ho pref (c:=!c) (by simpa only [Bool.not_not] using a) b
    (by simpa only [Bool.not_not] using e) (by simpa only [Bool.not_not] using cap)
  simp only [Bool.not_not] at live
  have cases₀ : (paired f).card=6 ∨ (paired f).card=7 ∨ (paired f).card=8 ∨ (paired f).card=9 := by omega
  rcases cases₀ with h|h|h|h
  · exact (six h).elim
  · exact ⟨Or.inl h,cap,live⟩
  · exact ⟨Or.inr h,cap,live⟩
  · exact (nine h).elim
end Cached8101.Cross
#print axioms Cached8101.Cross.residualEleven

