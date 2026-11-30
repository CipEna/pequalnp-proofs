import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Rules
namespace Cached8101.Cross.LinearBudget
open SixCore (core taggedInCore)
open Restricted (omissions)
open ProfileRoute (h v)
attribute [local irreducible] core vertices near pureSigns omissions
set_option maxHeartbeats 1100000
theorem shore (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) (W : Weights) {d}
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d) (rule : Rules W (paired f).card (core K.A K.B c).card d) :
    let k:=(paired f).card; let a:=(core K.A K.B c).card; let u:=(fringe K f c).card
    let z:=edges (tagged f c) (tagged f (!c)); let x:=edges (fringe K f c) (tagged f (!c))
    let eo:=edges (core K.A K.B c) (fringe K f (!c))
    W.assign*k+W.pure*k+W.fringe*u+W.demand*(k*(a-1))≤
      W.energy*z+W.outer*x+W.omitted*eo+W.demand*(z+x)+
        (pureSigns K f c).card*W.pureCap+(fringe K f (!c)).card*W.extraCap+
          ∑s∈mixed K f c,bonus W (h K f c s) (h K f (!c) s) := by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c
  let J:=labelsAll K f c; let P:=pureSigns K f c; let M:=mixed K f c; let X:=unpairedCoreSigns K f c
  let H:=h K f c; let N:=R.n; let Vv:=v K f c; let O:=(fun s => (omissions K c s).card)
  let en (s):=N s*(H s-1); let fe (s):=N s*Vv s; let cost (s):=H s*O s
  let T:=tagged f c; let B:=tagged f (!c); let A:=core K.A K.B c; let U:=fringe K f c; let Y:=fringe K f (!c)
  let bonusVal (s):=bonus W (H s) (h K f (!c) s)
  have tc : T.card=(paired f).card:=taggedCount ho c
  have covered:=pureNeeds K ho pref c
  have hs:=Nat.mul_le_mul_left W.pure covered.1
  have vs:=Nat.mul_le_mul_left W.fringe covered.2
  change W.pure*T.card≤W.pure*(∑s∈P,H s) at hs
  change W.fringe*U.card≤W.fringe*(∑s∈P,Vv s) at vs
  have size : (∑s∈J,N s)=T.card:=R.toPacking.groupSum
  have nsum:=congrArg (W.assign*·) size
  have tot:=R.totalCharges
  have es:=Nat.mul_le_mul_left W.energy tot.1
  change W.energy*(∑s∈J,en s)≤W.energy*edges T B at es
  have fsum : (∑s∈P,fe s)≤∑s∈J,fe s:=
    Finset.sum_le_sum_of_subset (pureSubsetFree.trans Finset.subset_union_left)
  have fs:=Nat.mul_le_mul_left W.outer (fsum.trans tot.2)
  change W.outer*(∑s∈P,fe s)≤W.outer*edges U B at fs
  have os:=Nat.mul_le_mul_left W.omitted (ownerOmitBudget K ho c)
  change W.omitted*(∑s∈X,O s)≤W.omitted*edges A Y at os
  have dem:=Nat.mul_le_mul_left W.demand (R.fullDemand ho pref)
  change W.demand*(T.card*(A.card-1))≤W.demand*(edges A B+∑s∈J,cost s) at dem
  have split : edges U B+edges T B=edges A B:=splitShore (taggedInCore ho pref c) B
  have extra : X.card≤Y.card:=Finset.card_image_le
  have xc:=Nat.mul_le_mul_right W.extraCap extra
  have parts (g : OperandId 20→Nat) : (∑s∈J,g s)=(∑s∈P,g s)+(∑s∈M,g s)+∑s∈X,g s:=sumParts K f c g
  change W.assign*(∑s∈J,N s)=W.assign*T.card at nsum
  rw [parts N] at nsum; rw [parts en] at es; rw [←split,parts cost] at dem
  simp only [Nat.mul_add] at es dem nsum
  obtain ⟨pure,extraRule,mix⟩:=applyRules K ho pref tight R W cap rule
  have sP:=Finset.sum_le_sum pure
  have sX:=Finset.sum_le_sum extraRule
  have sM:=Finset.sum_le_sum mix
  change (∑s∈P,(W.assign*N s+W.pure*H s+W.fringe*Vv s+W.demand*cost s))≤∑s∈P,(W.energy*en s+W.outer*fe s+W.pureCap) at sP
  change (∑s∈X,(W.assign*N s+W.demand*cost s))≤∑s∈X,(W.energy*en s+W.omitted*O s+W.extraCap) at sX
  change (∑s∈M,(W.assign*N s+W.demand*cost s))≤∑s∈M,(W.energy*en s+bonusVal s) at sM
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at sP sX sM
  change W.assign*(paired f).card+W.pure*(paired f).card+W.fringe*U.card+W.demand*((paired f).card*(A.card-1))≤
    W.energy*edges T B+W.outer*edges U B+W.omitted*edges A Y+W.demand*(edges T B+edges U B)+
      P.card*W.pureCap+Y.card*W.extraCap+∑s∈M,bonusVal s
  rw [←tc,Nat.mul_add]
  omega
end Cached8101.Cross.LinearBudget
#print axioms Cached8101.Cross.LinearBudget.shore
