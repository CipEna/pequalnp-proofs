import PEqualNP.Research.L_meta_8101.L_meta_8101_P23OwnerDiscount
namespace Cached8101.Cross.BlockBudget.Front21.Owner23
open SixCore (core coreMem taggedInCore)
open FreeRoute (g b G)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1800000
def backFee (d t g b:Nat):Nat:=t*fee d (g-1) b + (t-g)*(fee d g b-fee d (g-1) b)
theorem taggedPrice {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (S:ProfileRoute K f (!c))
    (H:FreeRoute K f (!c) S) (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (d:Nat):
    (∑s∈freeFor K f c,backFee d (F.t s) (g K f c s) (b K f c s))≤
    (actual K f c).z+d*(actual K f c).x+
      ∑s∈pureSigns K f (!c),g K f (!c) s*(d-(max (S.n s) (H.t s)-1)):=by
  classical
  let T:=tagged f c;let B:=fringe K f c;let U:=tagged f (!c)
  let price (v:V):=fee d (degree T v) (degree B v)
  have lo:=backTotal F (fun s=>backFee d (F.t s) (g K f c s) (b K f c s)) price (by
    intro s _
    let P:=F.group s;let C:=G K f c s
    let low:=fee d (g K f c s-1) (b K f c s)
    let high:=fee d (g K f c s) (b K f c s)
    have monoFee:low≤high:=mono (Nat.sub_le ..) le_rfl
    have per (p) (mem:p∈P):low+(if p∉C then high-low else 0)≤price (R.toPacking.mate p):=by
      have fr:=backFringeDegree F ho pref mem
      by_cases inC:p∈C
      · simp only [inC,not_true_eq_false,ite_false,add_zero]
        exact mono (backTagDegree F ho pref mem) fr
      · have cap:g K f c s≤degree T (R.toPacking.mate p):=by
          apply Finset.card_le_card;intro q qm
          have ne:q≠p:=fun eq=>inC (eq ▸ qm)
          exact Finset.mem_filter.mpr ⟨FreeRoute.taggedClearMem qm,F.forces ho pref mem (Finset.mem_union_left _ qm) ne⟩
        have full:high≤price (R.toPacking.mate p):=mono cap fr
        simp only [inC,not_false_eq_true,ite_true];omega
    have part:(P\C).card+(P∩C).card=P.card:=Finset.card_sdiff_add_card_inter P C
    have ct:(P∩C).card≤g K f c s:=Finset.card_le_card Finset.inter_subset_right
    have lower:F.t s-g K f c s≤(P\C).card:=by change P.card-_≤_;omega
    have need:=Nat.mul_le_mul_right (high-low) lower
    have total:=Finset.sum_le_sum per
    rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter] at total
    have eq:P.filter (fun p=>p∉C)=P\C:=by ext p;simp
    rw [eq,Finset.sum_const,smul_eq_mul] at total
    exact (Nat.add_le_add_left need (P.card*low)).trans total)
  have hi:=pureDiscount S H ho U 1 d (taggedInCore ho pref (!c)) (fun q _=>by split <;> decide)
  simp only [Bool.not_not] at hi
  have eq (s:OperandId 20):clearOf U B∩vertices K.A K.B s=G K f (!c) s:=by
    ext q;simp only [U,B,G,tagHeld,clearOf,Finset.mem_inter,Finset.mem_sdiff,Bool.not_not];tauto
  change _≤edges T U+d*edges B U+∑s∈pureSigns K f (!c),(clearOf U B∩vertices K.A K.B s).card*(d-(max (S.n s) (H.t s)-1)) at hi
  simp_rw [eq] at hi
  exact lo.trans hi
end Cached8101.Cross.BlockBudget.Front21.Owner23
#print axioms Cached8101.Cross.BlockBudget.Front21.Owner23.taggedPrice
