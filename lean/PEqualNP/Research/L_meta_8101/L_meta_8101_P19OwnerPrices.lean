import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ThinDemand
namespace Cached8101.Cross.BlockBudget.Prices19
open SixCore (core taggedInCore coreMem)
open ProfileRoute (h v)
open Restricted (omissions omissionPencil)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 1600000

/-- An integer price for one unit of an omission budget. The excess holder weight
can be charged only against the individual sign's available omissions. -/
theorem priceOne (rate h o cap:Nat) (bound:o≤cap):
    h*o≤rate*o+(h-rate)*cap:=by
  have le:h≤rate+(h-rate):=by omega
  calc
    h*o≤(rate+(h-rate))*o:=Nat.mul_le_mul_right o le
    _=rate*o+(h-rate)*o:=Nat.add_mul .. 
    _≤rate*o+(h-rate)*cap:=Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _

theorem priceSum {α:Type} [DecidableEq α] (X:Finset α) (H O cap:α→Nat)
    (rate budget:Nat) (lim:∀i∈X,O i≤cap i) (total:(∑i∈X,O i)≤budget):
    (∑i∈X,H i*O i)≤rate*budget+∑i∈X,(H i-rate)*cap i:=by
  have each:=Finset.sum_le_sum (s:=X) (fun i im=>priceOne rate (H i) (O i) (cap i) (lim i im))
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at each
  exact each.trans (Nat.add_le_add_right (Nat.mul_le_mul_left rate total) _)

theorem fringeOmissions {K f c} (ho:∀p,Owns K.A K.B p (f p)):
    (∑s∈unpairedCoreSigns K f c,(fringe K f c∩omissions K c s).card)≤(actual K f c).w:=by
  classical
  let X:=fringe K f c;let Y:=fringe K f (!c)
  have color (q) (qm:q∈Y):color q=(!c):=(coreMem.mp (Finset.mem_sdiff.mp qm).1).1
  have inj:Set.InjOn f ↑Y:=fun p pm q qm eq=>sameOwnerInjective ho ((color p pm).trans (color q qm).symm) eq
  change (∑s∈Y.image f,(X∩omissions K c s).card)≤edges X Y
  rw [Finset.sum_image inj];apply Finset.sum_le_sum;intro q qm
  apply Finset.card_le_card;intro p pm
  exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp pm).1,omissionPencil (color q qm) (ho q).1 (Finset.mem_inter.mp pm).2⟩

def premium (rate a h:Nat):=(h-rate)*min 5 (a-h)

theorem actualPrices {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (rate:Nat):
    let X:=unpairedCoreSigns K f c;let H:=h K f c;let a:=(core K.A K.B c).card
    let k:=(paired f).card;let D:=actual K f c
    ((∑s∈X,H s*(omissions K c s).card)≤ rate*(D.y+D.w)+∑s∈X,premium rate a (H s)) ∧
    ((∑s∈X,H s*tagMarkers K f c s)≤ rate*D.y+∑s∈X,premium rate k (H s)) ∧
    ((∑s∈X,H s*(fringe K f c∩omissions K c s).card)≤rate*D.w+
      ∑s∈X,(H s-rate)*min 5 (fringe K f c).card):=by
  dsimp only
  let X:=unpairedCoreSigns K f c;let H:=h K f c;let O:=fun s=>(omissions K c s).card
  have frSplit:(actual K f c).w+(actual K f c).y=edges (core K.A K.B c) (fringe K f (!c)):=
    splitShore (taggedInCore ho pref c) _
  have bound (s) (sm:s∈X):O s≤5:=ownerOmitPoint K ho c (fun p _=>maxDegree _ p) sm
  refine ⟨priceSum X H O _ rate _ ?_ ?_,priceSum X H (tagMarkers K f c) _ rate _ ?_ (markerSum K ho c),
      priceSum X H _ _ rate _ ?_ (fringeOmissions ho)⟩
  · intro s sm
    apply le_min (bound s sm)
    have a:=omissionBudget K ho pref c s;change _+_+O s≤_ at a;omega
  · have o:=ownerOmitBudget K ho c
    change (∑s∈X,O s)≤edges (core K.A K.B c) (fringe K f (!c)) at o
    rw [←frSplit] at o;omega
  · intro s sm;apply le_min
    · exact (Finset.card_le_card (Finset.inter_subset_right : tagOmit K f c s⊆omissions K c s)).trans (bound s sm)
    · have a:=disjointMarkers (s:=s) (c:=c) ho;omega
  · intro s sm;exact le_min ((Finset.card_le_card Finset.inter_subset_right).trans (bound s sm))
      (Finset.card_le_card Finset.inter_subset_left)
end Cached8101.Cross.BlockBudget.Prices19
#print axioms Cached8101.Cross.BlockBudget.Prices19.actualPrices
