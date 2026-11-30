import PEqualNP.Research.L_meta_8101.L_meta_8101_P9NineBoundary
namespace Cached8101.Cross
open SixCore (core)
structure MatchedIncidence (K : Candidate) (f : V→OperandId 20) : Prop where
  incidence13Shape : ∀c, (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 → edges (core K.A K.B c) (core K.A K.B (!c))=13 →
    let k:=(paired f).card; let p:=(pureSigns K f c).card; let q:=(pureSigns K f (!c)).card
    let z:=edges (tagged f c) (tagged f (!c)); let m:=(mixed K f c).card
    (k=7 → p=2 ∧ q=2 ∧ m=1 ∧ (z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=10)) ∧
      (k=8 → p=2 ∧ ((q=1 ∧ m=3 ∧ 7≤z ∧ z≤10) ∨ (q=2 ∧ m=2 ∧ 6≤z ∧ z≤12) ∨ (q=3 ∧ m=1 ∧ 6≤z ∧ z≤10)))
  incidence13Floor : ∀c, (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 → edges (core K.A K.B c) (core K.A K.B (!c))=13 →
    let k:=(paired f).card; let d:=(incidentOwners f c).card; let z:=edges (tagged f c) (tagged f (!c))
    (k=7 → 6+d≤z) ∧ (k=8 → 8+d≤z) ∧
      (k=9 → 12+d≤z ∧ (pureSigns K f (!c)).card≤3 ∧
        edges (core K.A K.B c) (core K.A K.B (!c) \ tagged f (!c))+d≤1)
  nineBoundary : ∀c, (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 → edges (core K.A K.B c) (core K.A K.B (!c))=13 → (paired f).card=9 →
    (pureSigns K f (!c)).card=2 ∧ (mixed K f c).card=3 ∧
    (clearLabels K f c).card=5 ∧ clearLabels K f c=freeFor K f c ∧
    (∀s∈mixed K f c,Disjoint (vertices K.A K.B s) (unpairedVertices K f c))
  matchedFloor : ∀c, let k:=(paired f).card; let d:=(incidentOwners f c).card
    let u:=(core K.A K.B c).card-k; let v:=(core K.A K.B (!c)).card-k
    let m:=(mixed K f c).card; let j:=(k-2+m+u+v)/2
    let z:=edges (tagged f c) (tagged f (!c))
    d≤j ∧ k+d≤3*j ∧ 2*k+d≤z+2*j ∧ 4*k+d≤z+6*j
  visitorFloor : ∀c, let k:=(paired f).card; let d:=(incidentOwners f c).card
    let z:=edges (tagged f c) (tagged f (!c))
    let j:=(liveLabels K f c ∪ unpairedCoreSigns K f c).card; let p:=(pureSigns K f c).card
    (2*k+d≤z+j+p ∧ 4*k+d≤z+4*j+2*p) ∨ (2*k+d+2≤z+2*j ∧ 4*k+d+6≤z+6*j)
  squareFloor : (∀c,(core K.A K.B c).card=(paired f).card) → ∀c, let k:=(paired f).card; let m:=(mixed K f c).card
    let p:=(k-2-m)/2; let j:=p+m
    let d:=(incidentOwners f c).card; let z:=edges (core K.A K.B c) (core K.A K.B (!c))
    (2*k+d≤z+j+p ∧ 4*k+d≤z+4*j+2*p) ∨ (2*k+d+2≤z+2*j ∧ 4*k+d+6≤z+6*j)
  squareSparse : (∀c,(core K.A K.B c).card=(paired f).card) → ∀c, let k:=(paired f).card; let m:=(mixed K f c).card; let d:=(incidentOwners f c).card
    let z:=edges (core K.A K.B c) (core K.A K.B (!c))
    (k=9 → z≤13 → 3≤m) ∧
    (k=9 → z=12 → m=3 → (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧ d=0) ∧
    (k=10 → z≤15 → 1≤m)
theorem matchedIncidence (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : MatchedIncidence K f :=
  ⟨fun _ a b e => thirteenShape K ho pref a b e,
    fun _ a b e => thirteenTagFloor K ho pref a b e,
    fun _ a b e k => nineAtThirteen K ho pref a b e k,
    globalMatchedFloor K ho pref,
    visitorOrSpare K ho pref,
    squareVisitors K ho pref,
    squareTwelve K ho pref⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.matchedIncidence
