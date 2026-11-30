import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ShapeBridge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9T7Both
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9T8Both
namespace Cached8101.Cross
open SixCore (core)
open ScoreTable
theorem thirteenShape (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) :
    let k:=(paired f).card; let p:=(pureSigns K f c).card; let q:=(pureSigns K f (!c)).card
    let z:=edges (tagged f c) (tagged f (!c)); let m:=(mixed K f c).card
    (k=7 → p=2 ∧ q=2 ∧ m=1 ∧ (z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=10)) ∧
      (k=8 → p=2 ∧ ((q=1 ∧ m=3 ∧ 7≤z ∧ z≤10) ∨ (q=2 ∧ m=2 ∧ 6≤z ∧ z≤12) ∨ (q=3 ∧ m=1 ∧ 6≤z ∧ z≤10))) := by
  have parts:=partsCount K ho c
  constructor
  · intro h
    have sh:=actualShape K ho pref a b e h (Or.inl rfl) T7A.table T7B.table T7Both.checked
    obtain ⟨p,seven,_⟩:=sh; obtain ⟨q,lo,hi,neq⟩:=seven rfl
    omega
  · intro h
    have sh:=actualShape K ho pref a b e h (Or.inr rfl) T8A.table T8B.table T8Both.checked
    obtain ⟨p,_,eight⟩:=sh; obtain ⟨qb,lo,hi,one,three⟩:=eight rfl
    have pos : 0<(pureSigns K f (!c)).card := by
      obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f (!c)).card by rw [taggedCount ho,h]; decide)
      obtain ⟨s,sm,_⟩:=corePureSign K ho (SixCore.taggedInCore ho pref _ xt)
      exact Finset.card_pos.mpr ⟨s,sm⟩
    omega
end Cached8101.Cross
#print axioms Cached8101.Cross.thirteenShape

