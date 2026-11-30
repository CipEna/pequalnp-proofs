import PEqualNP.Research.L_meta_8101.L_meta_8101_P22ClearFringeCover
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalCase
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19ColumnModel
namespace Cached8101.Cross.BlockBudget.Front21
namespace Owner23
open SixCore (core coreMem taggedInCore)
open Restricted (omissions omissionPencil)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1800000
/-- At a clear vertex, charge its tagged degree up to a floor. The charge
remains monotone when a first fringe neighbor removes the discount. -/
def fee (d i j:Nat):Nat:=i+d*j+(if j=0 then d-i else 0)
theorem mono {d i j I J:Nat} (hi:i≤I) (hj:j≤J):fee d i j≤fee d I J:=by
  unfold fee
  by_cases a:j=0 <;> by_cases b:J=0
  · simp only [a,b,mul_zero,add_zero,ite_true];omega
  · have pay:d≤d*J:=by simpa using Nat.mul_le_mul_left d (show 1≤J by omega)
    simp only [a,b,mul_zero,add_zero,ite_true,ite_false];omega
  · omega
  · have pay:=Nat.mul_le_mul_left d hj
    simp only [a,b,ite_false,add_zero];omega
theorem countLayers (d a:Nat):(∑i∈Finset.range d,(if a≤ i then 1 else 0))=d-a:=by
  induction d with
  | zero=>simp
  | succ d ih=>rw [Finset.sum_range_succ,ih];split <;> omega
theorem pureDiscount {K f c} (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (U:Finset V) (a d:Nat)
    (inside:U⊆core K.A K.B c) (tax:∀q∈U,(if q∈tagged f c then 1 else 0)≤a):
    (∑q∈U,fee d (degree (tagged f (!c)) q) (degree (fringe K f (!c)) q))≤
    edges (tagged f (!c)) U+d*edges (fringe K f (!c)) U+
      ∑s∈pureSigns K f c,(clearOf U (fringe K f (!c))∩vertices K.A K.B s).card*(d-(max (R.n s) (F.t s)-a)):=by
  classical
  let A:=tagged f (!c); let B:=fringe K f (!c)
  let T:=clearOf U B
  let v (s:OperandId 20):=(T∩vertices K.A K.B s).card
  let n (s:OperandId 20):=max (R.n s) (F.t s)
  have one (i:Nat):
      (∑q∈U,(if degree B q=0 ∧ degree A q≤ i then 1 else 0))≤
        ∑s∈pureSigns K f c, (if n s-a≤ i then 1 else 0)*v s:=by
    have cov:=lowPureCover R F ho T true i a (Finset.sdiff_subset.trans inside)
      (fun q h=>tax q (Finset.sdiff_subset h))
      (fun _ q h=>Finset.mem_sdiff.mpr ⟨inside (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)
    have eq:U.filter (fun q=>degree B q=0 ∧ degree A q≤ i)=T.filter (fun q=>degree A q≤ i):=by
      ext q;simp only [T,clearOf,Finset.mem_filter,Finset.mem_sdiff,Owner19.noNear];tauto
    rw [←Finset.card_filter,eq]
    refine cov.trans (Finset.sum_le_sum fun s _=>?_);change (if n s≤ i+a then v s else 0)≤_
    by_cases h:n s-a≤ i
    · have hl:n s≤ i+a:=by omega
      simp only [h,hl,ite_true,one_mul,le_refl]
    · have hl:¬ n s≤ i+a:=by omega
      simp only [h,hl,ite_false,zero_mul,le_refl]
  have over q:(∑i∈Finset.range d,(if degree B q=0 ∧ degree A q≤ i then 1 else 0))=
      if degree B q=0 then d-degree A q else 0:=by
    by_cases h:degree B q=0
    · simp only [h,true_and,ite_true];exact countLayers _ _
    · simp [h]
  have earned s:(∑i∈Finset.range d,(if n s-a≤ i then 1 else 0)*v s)=v s*(d-(n s-a)):=by
    rw [←Finset.sum_mul,countLayers,Nat.mul_comm]
  have low:=Finset.sum_le_sum (s:=Finset.range d) (fun i _=>one i)
  rw [Finset.sum_comm (s:=Finset.range d) (t:=U),Finset.sum_comm (s:=Finset.range d) (t:=pureSigns K f c)] at low
  simp_rw [over,earned] at low
  change (∑q∈U,fee d (degree A q) (degree B q))≤edges A U+d*edges B U+_
  simp only [fee,Finset.sum_add_distrib,←Finset.mul_sum,edges]
  exact Nat.add_le_add_left low _
theorem ownerFringe {K f c} (R:ProfileRoute K f (!c)) (F:FreeRoute K f (!c) R)
    (ho:∀x,Owns K.A K.B x (f x)) (d:Nat):
    (∑s∈unpairedCoreSigns K f c,fee d (tagMarkers K f c s) (omF K f c s))≤
    (actual K f c).y+d*(actual K f c).w+
      ∑s∈pureSigns K f (!c),FreeRoute.b K f (!c) s*(d-max (R.n s) (F.t s)):=by
  classical
  let U:=fringe K f (!c);let T:=tagged f c;let B:=fringe K f c
  have col (q) (qm:q∈U):color q=(!c):=(coreMem.mp (Finset.mem_sdiff.mp qm).1).1
  have inj:Set.InjOn f ↑U:=fun q qm z zm eq=>sameOwnerInjective ho ((col _ qm).trans (col _ zm).symm) eq
  have lo:(∑s∈unpairedCoreSigns K f c,fee d (tagMarkers K f c s) (omF K f c s))≤
      ∑q∈U,fee d (degree T q) (degree B q):=by
    change (∑s∈U.image f,_)≤_;rw [Finset.sum_image inj];apply Finset.sum_le_sum;intro q qm
    apply mono
    · apply Finset.card_le_card;intro p pm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp pm).1,omissionPencil (col _ qm) (ho q).1 (Finset.mem_inter.mp pm).2⟩
    · apply Finset.card_le_card;intro p pm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp pm).1,omissionPencil (col _ qm) (ho q).1 (Finset.mem_inter.mp pm).2⟩
  have hi:=pureDiscount R F ho U 0 d Finset.sdiff_subset (fun q h=>by rw [if_neg (Finset.mem_sdiff.mp h).2])
  simp only [Bool.not_not,Nat.sub_zero] at hi
  have eq (s:OperandId 20):clearOf U B∩vertices K.A K.B s=FreeRoute.B K f (!c) s:=by
    ext q;simp only [U,B,FreeRoute.B,fringeHeld,clearOf,Finset.mem_inter,Finset.mem_sdiff,Bool.not_not];tauto
  change _≤edges T U+d*edges B U+∑s∈pureSigns K f (!c),(clearOf U B∩vertices K.A K.B s).card*(d-max (R.n s) (F.t s)) at hi
  simp_rw [eq] at hi
  exact lo.trans hi
end Owner23
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.Owner23.ownerFringe
