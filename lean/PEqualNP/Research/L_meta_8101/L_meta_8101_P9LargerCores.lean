import PEqualNP.Research.L_meta_8101.L_meta_8101_P9TwoLabelBridge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9SharpWindows
namespace Cached8101.Cross
open SixCore (core)
attribute [local irreducible] core near pureSigns unusedSigns
set_option maxHeartbeats 900000
theorem uniformSquareGainTwo (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (full : ∀c,(core K.A K.B c).card=(paired f).card) (c) :
    let k:=(paired f).card; let m:=(mixed K f c).card; let p:=(k-2-m)/2; let j:=p+m
    let z:=edges (core K.A K.B c) (core K.A K.B (!c))
    4*k≤z+6*p ∨ 4*k+2≤z+4*j+2*p ∨ (2*k+2≤z+2*j ∧ 4*k+6≤z+6*j) := by
  have per (s) := by
    have u:=unpairedSize K ho pref s; rw [full] at u
    have empty:=Finset.card_eq_zero.mp (by omega : (unpairedVertices K f s).card=0)
    exact twoLabelVisitors K ho pref s (tagged f s) (Finset.Subset.refl _) (fun p _ y ym => by simp [empty] at ym)
  have cap (s) : (clearLabels K f s).card≤(pureSigns K f s).card+(mixed K f s).card:=by
    have incl : clearLabels K f s⊆liveLabels K f s∪unpairedCoreSigns K f s:=
      (Finset.filter_subset _ _ : clearLabels K f s⊆liveLabels K f s).trans Finset.subset_union_left
    have q:=slotsCap K ho pref s; rw [full,Nat.sub_self,Nat.add_zero] at q
    exact (Finset.card_le_card incl).trans q
  have vl:=per c; have vr:=per (!c)
  have cl:=cap c; have cr:=cap (!c)
  have pl:=partsCount K ho c; have pr:=partsCount K ho (!c)
  dsimp only at vl vr ⊢
  simp only [Bool.not_not] at vr pr
  rw [symmetric (tagged f (!c)) (tagged f c),taggedCount ho] at vr
  rw [taggedCount ho] at vl
  have same (s) : tagged f s=core K.A K.B s:=Finset.eq_of_subset_of_card_le (SixCore.taggedInCore ho pref s)
    (by rw [taggedCount ho,full])
  rw [←same c,←same (!c)]
  by_cases side : (pureSigns K f c).card≤(pureSigns K f (!c)).card <;> omega

theorem tenByTenAtFifteen (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (k : (paired f).card=10) (c)
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=15) : 3≤(mixed K f c).card := by
  have full (s) : (core K.A K.B s).card=(paired f).card := by
    by_cases eq : s=c
    · exact eq ▸ a.trans k.symm
    · exact (boolOpposite (Ne.symm eq)) ▸ b.trans k.symm
  have h:=uniformSquareGainTwo K ho pref full c
  dsimp only at h; rw [k,e] at h; omega
end Cached8101.Cross
#print axioms Cached8101.Cross.uniformSquareGainTwo
#print axioms Cached8101.Cross.tenByTenAtFifteen

