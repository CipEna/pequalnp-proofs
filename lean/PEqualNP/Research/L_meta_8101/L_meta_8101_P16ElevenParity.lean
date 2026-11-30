import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ElevenGeometry
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ValidRows
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 950000
theorem oddTaggedMass {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (odd:∀v∈core K.A K.B (!c),degree (core K.A K.B c) v=1 ∨ degree (core K.A K.B c) v=3):
    ∃n:Nat,(actual K f c).z+(actual K f c).x=(paired f).card+2*n:=by
  classical
  let A:=core K.A K.B c;let T:=tagged f (!c)
  let w:=fun p=>if degree A p=3 then 1 else 0
  have eq (p) (pm:p∈T):degree A p=1+2*w p:=by
    rcases odd p (taggedInCore ho pref (!c) pm) with o|t
    · change degree A p=1+2*(if degree A p=3 then 1 else 0);rw [o];decide
    · change degree A p=1+2*(if degree A p=3 then 1 else 0);rw [t];decide
  have v:=Finset.sum_congr rfl eq
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul,Nat.mul_one] at v
  have split:=splitShore (taggedInCore ho pref c) T
  change (actual K f c).x+(actual K f c).z=edges A T at split
  change edges A T=T.card+2*∑p∈T,w p at v
  have size:T.card=(paired f).card:=taggedCount ho (!c)
  exact ⟨_,by rw [Nat.add_comm,split,v,size]⟩
theorem eightTenDegreeTwo {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (k:(paired f).card=8)
    (d:actual K f c=⟨10,1,3,1⟩):∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤2:=by
  have g:=elevenDegrees (c:=c) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) a b e
  rcases g.2.2.2.2 with ok|⟨_,other⟩;exact ok
  obtain ⟨n,h⟩:=oddTaggedMass ho pref other;rw [d,k] at h;change 11=8+2*n at h;omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.eightTenDegreeTwo
