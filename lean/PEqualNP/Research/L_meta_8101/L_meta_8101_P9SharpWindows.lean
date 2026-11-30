import PEqualNP.Research.L_meta_8101.L_meta_8101_P9VisitorBridge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ThirteenShapes
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] near core pureSigns unusedSigns
set_option maxHeartbeats 900000
theorem thirteenTagFloor (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) :
    let k:=(paired f).card; let d:=(incidentOwners f c).card; let z:=edges (tagged f c) (tagged f (!c))
    (k=7 → 6+d≤z) ∧ (k=8 → 8+d≤z) ∧
      (k=9 → 12+d≤z ∧ (pureSigns K f (!c)).card≤3 ∧
        edges (core K.A K.B c) (core K.A K.B (!c) \ tagged f (!c))+d≤1) := by
  have s:=thirteenShape K ho pref a b e
  have lc:=thirteenLabels K ho pref a b e
  have lu:=thirteenOtherUnique K ho pref a b e
  have ac (s) : (liveLabels K f s ∪ unpairedCoreSigns K f s).card≤(liveLabels K f s).card+((core K.A K.B (!s)).card-(paired f).card) := by
    have u:=unpairedSize K ho pref s
    have n : (unpairedCoreSigns K f s).card≤(unpairedVertices K f s).card:=Finset.card_image_le
    have j:=Finset.card_union_le (liveLabels K f s) (unpairedCoreSigns K f s)
    omega
  have l:=visitorOrSpare K ho pref c; have r:=visitorOrSpare K ho pref (!c)
  have jl:=ac c; have jr:=ac (!c); have sl:=slotsCap K ho pref c
  dsimp only at l r s ⊢
  simp only [Bool.not_not] at r jr
  rw [←incidentSymmetry K ho c,symmetric (tagged f (!c)) (tagged f c)] at r
  constructor
  · intro h; have w:=s.1 h; omega
  constructor
  · intro h; have w:=s.2 h; omega
  · intro h
    have parts:=partsCount K ho c
    obtain ⟨live,pure,mix⟩:=nineThirteenLive K ho pref a b e h
    have up : edges (tagged f c) (tagged f (!c))≤13:=
      (edgesMono (taggedInCore ho pref c) (taggedInCore ho pref (!c))).trans e.le
    have floor : 12+(incidentOwners f c).card≤edges (tagged f c) (tagged f (!c)) := by
      by_cases q : (pureSigns K f (!c)).card≤2 <;> omega
    have qt : (pureSigns K f (!c)).card≤3 := by omega
    have eq : tagged f c=core K.A K.B c:=Finset.eq_of_subset_of_card_le (taggedInCore ho pref c) (by rw [a,taggedCount ho,h])
    have sum:=Finset.sum_sdiff (f:=degree (core K.A K.B c)) (taggedInCore ho pref (!c))
    change edges (core K.A K.B c) (core K.A K.B (!c) \ tagged f (!c))+edges (core K.A K.B c) (tagged f (!c))=edges (core K.A K.B c) (core K.A K.B (!c)) at sum
    rw [←eq] at sum
    rw [←eq] at e ⊢
    exact ⟨floor,qt,by omega⟩

theorem squareVisitors (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (full : ∀c,(core K.A K.B c).card=(paired f).card) (c) :
    let k:=(paired f).card; let m:=(mixed K f c).card
    let p:=(k-2-m)/2; let j:=p+m
    let d:=(incidentOwners f c).card; let z:=edges (core K.A K.B c) (core K.A K.B (!c))
    (2*k+d≤z+j+p ∧ 4*k+d≤z+4*j+2*p) ∨ (2*k+d+2≤z+2*j ∧ 4*k+d+6≤z+6*j) := by
  have vl:=visitorOrSpare K ho pref c; have vr:=visitorOrSpare K ho pref (!c)
  have cl:=slotsCap K ho pref c; have cr:=slotsCap K ho pref (!c)
  have pl:=partsCount K ho c; have pr:=partsCount K ho (!c)
  dsimp only at vl vr ⊢
  simp only [Bool.not_not] at vr cr pr
  rw [←incidentSymmetry K ho c,symmetric (tagged f (!c)) (tagged f c)] at vr
  have same (s) : tagged f s=core K.A K.B s:=Finset.eq_of_subset_of_card_le (taggedInCore ho pref s)
    (by rw [taggedCount ho,full])
  rw [←same c,←same (!c)]
  rw [full,Nat.sub_self,Nat.add_zero] at cl cr
  by_cases side : (pureSigns K f c).card≤(pureSigns K f (!c)).card <;> omega

theorem squareTwelve (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (full : ∀c,(core K.A K.B c).card=(paired f).card) (c) :
    let k:=(paired f).card; let m:=(mixed K f c).card; let d:=(incidentOwners f c).card
    let z:=edges (core K.A K.B c) (core K.A K.B (!c))
    (k=9 → z≤13 → 3≤m) ∧
    (k=9 → z=12 → m=3 → (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧ d=0) ∧
    (k=10 → z≤15 → 1≤m) := by
  have s:=squareVisitors K ho pref full c
  have actual (c) := visitorOrSpare K ho pref c
  have caps (c):=(slotsCap K ho pref c)
  have pl:=partsCount K ho c; have pr:=partsCount K ho (!c)
  have vl:=actual c; have vr:=actual (!c); have cl:=caps c; have cr:=caps (!c)
  dsimp only at s vl vr ⊢
  simp only [Bool.not_not] at vr cr pr
  rw [←incidentSymmetry K ho c,symmetric (tagged f (!c)) (tagged f c)] at vr
  have same (s) : tagged f s=core K.A K.B s:=Finset.eq_of_subset_of_card_le (taggedInCore ho pref s)
    (by rw [taggedCount ho,full])
  rw [same c,same (!c)] at vl vr
  rw [full,Nat.sub_self,Nat.add_zero] at cl cr
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.thirteenTagFloor
#print axioms Cached8101.Cross.squareVisitors
#print axioms Cached8101.Cross.squareTwelve

