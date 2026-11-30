import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ApplyRows
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] core vertices near pureSigns omissions
set_option maxHeartbeats 1400000
def need (W : Weights) (k a u : Nat) :=
  W.assign*k+W.free*k+W.pure*k+W.fringe*u+W.clearTag*k+W.clearFr*u+W.demand*(k*(a-1))
def pay (W : Weights) (D : Caps) (p o : Nat) :=
  W.energy*D.z+W.outer*D.x+W.clearEn*D.z+W.clearOut*D.x+W.omitted*(D.y+D.w)+
    W.demand*(D.z+D.x)+W.clearTag*D.y+W.clearFr*D.w+p*W.pureCap+o*W.extraCap
theorem shore (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c) (W : Weights) {C d r}
    (cap : ∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤d)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤r) (window : Within (actual K f c) C)
    (rule : Rules W (paired f).card (core K.A K.B c).card d r C) :
    need W (paired f).card (core K.A K.B c).card (fringe K f c).card ≤
      pay W (actual K f c) (pureSigns K f c).card (fringe K f (!c)).card+
      ∑s∈mixed K f c,bonus W (h K f c s) (h K f (!c) s) := by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let J:=labelsAll K f c; let P:=pureSigns K f c; let M:=mixed K f c; let X:=unpairedCoreSigns K f c; let L:=freeFor K f c
  let H:=h K f c; let N:=R.n; let Vv:=v K f c; let O:=fun s => (omissions K c s).card
  let T:=F.t; let G:=FreeRoute.g K f c; let I:=FreeRoute.b K f c
  let eps (s):=en (N s) (H s); let phi (s):=N s*Vv s; let costD (s):=H s*O s
  let eta (s):=ce (T s) (G s); let xi (s):=T s*I s
  let A:=core K.A K.B c; let U:=fringe K f c; let Y:=fringe K f (!c); let V:=tagged f c; let B:=tagged f (!c)
  let k:=(paired f).card; let z:=edges V B; let x:=edges U B; let y:=edges V Y; let w:=edges U Y
  let value (s):=bonus W (H s) (h K f (!c) s)
  have tc : V.card=k:=taggedCount ho c
  have split : x+z=edges A B:=splitShore (taggedInCore ho pref c) B
  have split' : w+y=edges A Y:=splitShore (taggedInCore ho pref c) Y
  have parts (g : OperandId 20→Nat) : (∑s∈J,g s)=(∑s∈P,g s)+(∑s∈M,g s)+∑s∈X,g s:=sumParts K f c g
  have freeParts (g : OperandId 20→Nat) : (∑s∈L,g s)=(∑s∈P,g s)+∑s∈M,g s:=by
    have q:=Finset.sum_sdiff (f:=g) (pureSubsetFree (K:=K) (f:=f) (c:=c))
    exact q.symm.trans (Nat.add_comm _ _)
  have ps:=pureNeeds K ho pref c
  have hs:=Nat.mul_le_mul_left W.pure ps.1
  have vs:=Nat.mul_le_mul_left W.fringe ps.2
  change W.pure*V.card≤W.pure*(∑s∈P,H s) at hs
  change W.fringe*U.card≤W.fringe*(∑s∈P,Vv s) at vs
  have cp:=FreeRoute.pureCover K ho pref c
  have gs:=Nat.mul_le_mul_left W.clearTag cp.1; have bs:=Nat.mul_le_mul_left W.clearFr cp.2
  change W.clearTag*k≤W.clearTag*((∑s∈P,G s)+y) at gs
  change W.clearFr*U.card≤W.clearFr*((∑s∈P,I s)+w) at bs
  have ns:=congrArg (W.assign*·) R.toPacking.groupSum
  have ts:=congrArg (W.free*·) (F.count ho)
  change W.assign*(∑s∈J,N s)=W.assign*V.card at ns
  change W.free*(∑s∈L,T s)=W.free*k at ts
  have eb:=R.totalCharges; have cb:=F.totals ho pref
  have es:=Nat.mul_le_mul_left W.energy eb.1; have cs:=Nat.mul_le_mul_left W.clearEn cb.1
  change W.energy*(∑s∈J,eps s)≤W.energy*z at es
  change W.clearEn*(∑s∈L,eta s)≤W.clearEn*z at cs
  have fsub : (∑s∈P,phi s)≤∑s∈J,phi s:=Finset.sum_le_sum_of_subset (pureSubsetFree.trans Finset.subset_union_left)
  have csub : (∑s∈P,xi s)≤∑s∈L,xi s:=Finset.sum_le_sum_of_subset pureSubsetFree
  have fs:=Nat.mul_le_mul_left W.outer (fsub.trans eb.2)
  have xs:=Nat.mul_le_mul_left W.clearOut (csub.trans cb.2)
  change W.outer*(∑s∈P,phi s)≤W.outer*x at fs
  change W.clearOut*(∑s∈P,xi s)≤W.clearOut*x at xs
  have os:=Nat.mul_le_mul_left W.omitted (ownerOmitBudget K ho c)
  change W.omitted*(∑s∈X,O s)≤W.omitted*edges A Y at os
  have dm:=Nat.mul_le_mul_left W.demand (R.fullDemand ho pref)
  change W.demand*(V.card*(A.card-1))≤W.demand*(edges A B+∑s∈J,costD s) at dm
  have extra : X.card≤Y.card:=Finset.card_image_le
  have xc:=Nat.mul_le_mul_right W.extraCap extra
  rw [parts N,tc] at ns; rw [freeParts T] at ts; rw [parts eps] at es; rw [freeParts eta] at cs
  rw [←split,parts costD,tc] at dm; rw [←split'] at os; rw [tc] at hs
  simp only [Nat.mul_add] at ns ts es cs dm gs bs os
  obtain ⟨pRow,xRow,mRow⟩:=applyRows K ho pref tight R F W cap row window rule
  have pSum:=Finset.sum_le_sum pRow; have xSum:=Finset.sum_le_sum xRow; have mSum:=Finset.sum_le_sum mRow
  change (∑s∈P,(W.assign*N s+W.free*T s+W.demand*costD s+W.pure*H s+W.fringe*Vv s+W.clearTag*G s+W.clearFr*I s))≤
    ∑s∈P,(W.energy*eps s+W.clearEn*eta s+W.outer*phi s+W.clearOut*xi s+W.pureCap) at pSum
  change (∑s∈X,(W.assign*N s+W.demand*costD s))≤∑s∈X,(W.energy*eps s+W.omitted*O s+W.extraCap) at xSum
  change (∑s∈M,(W.assign*N s+W.free*T s+W.demand*costD s))≤∑s∈M,(W.energy*eps s+W.clearEn*eta s+value s) at mSum
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at pSum xSum mSum
  change need W k A.card U.card≤pay W ⟨z,x,y,w⟩ P.card Y.card+∑s∈M,value s
  simp only [need,pay,Nat.mul_add]
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.shore
