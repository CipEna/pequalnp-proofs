import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Coupled
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1800000
def primaryLive (n h:Nat):Nat:=if 2≤h then n else 0
theorem primaryTotal {K f c} (R:ProfileRoute K f c) (need:OperandId 20→Nat) (fee:V→Nat)
    (lim:∀s∈labelsAll K f c,need s≤∑p∈R.toPacking.group s,fee (R.toPacking.mate p)):
    (∑s∈labelsAll K f c,need s)≤∑y∈tagged f (!c),fee y:=by
  classical
  have total:=Finset.sum_le_sum lim
  have map:(tagged f c:Set V).MapsTo R.toPacking.label ↑(labelsAll K f c):=fun p pt=>R.toPacking.labels p pt
  unfold Packing.group at total;rw [Finset.sum_fiberwise_of_maps_to map] at total
  refine total.trans ?_
  rw [←Finset.sum_image R.toPacking.unique];exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates)
theorem primaryMeters {K f c} (R:ProfileRoute K f c):
    (∑s∈labelsAll K f c,R.n s*(v K f c s-1))+(meter K f (!c)).dirty≤(actual K f c).x ∧
    (∑s∈labelsAll K f c,primaryLive (R.n s) (h K f c s))+(meter K f (!c)).hot≤(actual K f c).z:=by
  classical
  let Q:=tagged f (!c);let U:=fringe K f c;let A:=tagged f c
  have extra:=primaryTotal R (fun s=>R.n s*(v K f c s-1)) (fun y=>degree U y-1) (by
    intro s _;have low:=Finset.sum_le_sum (s:=R.toPacking.group s) (fun p pg=>Nat.sub_le_sub_right (R.perTag pg).2 1)
    simpa only [Finset.sum_const,smul_eq_mul] using low)
  have live:=primaryTotal R (fun s=>primaryLive (R.n s) (h K f c s)) (fun y=>if 0<degree A y then 1 else 0) (by
    intro s _;unfold primaryLive;split
    · rename_i large
      have step:=Finset.sum_le_sum (s:=R.toPacking.group s) (fun p pg=>
        show 1≤(if 0<degree A (R.toPacking.mate p) then 1 else 0) by
          have low: h K f c s-1≤degree A (R.toPacking.mate p):=(R.perTag pg).1
          rw [if_pos (by omega)])
      simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_one] using step
    · exact Nat.zero_le _)
  rw [←Finset.card_filter] at live
  have fr:=occupiedSplit Q (degree U);have tg:=occupiedSplit Q (degree A)
  have eqF:(meter K f (!c)).dirty=(Q.filter fun y=>0<degree U y).card:=by simp only [meter,Q,U,Bool.not_not]
  have eqT:(meter K f (!c)).hot=∑y∈Q,(degree A y-1):=by simp only [meter,Q,A,Bool.not_not]
  rw [eqF,eqT];change _≤(∑y∈Q,degree U y) ∧ _≤∑y∈Q,degree A y
  change _≤∑y∈Q,(degree U y-1) at extra
  change _≤(Q.filter fun y=>0<degree A y).card at live
  omega
def Atom.primaryFringe (a:Atom):Nat:=a.n*(a.v-1)
def Atom.primaryTag (a:Atom):Nat:=primaryLive a.n a.h
structure PrimaryFits (m:Params) (other:Meter) (L:Ledger):Prop where
  fringe : L.total (fun a=>(a.primaryFringe:Int))+(other.dirty:Int)≤m.D.x
  tag : L.total (fun a=>(a.primaryTag:Int))+(other.hot:Int)≤m.D.z
theorem actualPrimaryFits {K f c d r e} (rev:Bool) {R:ProfileRoute K f c} (F:FreeRoute K f c R):
    PrimaryFits (paramsOf K f c rev d r e) (meter K f (!c)) (deck F rev):=by
  have bounds:=primaryMeters R
  rw [orderedParts,orderedParts] at bounds
  constructor
  · rw [castMass,←Nat.cast_add];apply Int.ofNat_le.mpr
    exact bounds.1
  · rw [castMass,←Nat.cast_add];apply Int.ofNat_le.mpr
    exact bounds.2
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.actualPrimaryFits
