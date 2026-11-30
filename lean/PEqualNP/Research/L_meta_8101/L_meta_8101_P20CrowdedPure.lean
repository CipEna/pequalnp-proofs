import PEqualNP.Research.L_meta_8101.L_meta_8101_P20FringePrice
namespace Cached8101.Cross.BlockBudget.Owners20
open ProfileRoute (h v)
attribute [local irreducible] vertices near pureSigns
set_option maxHeartbeats 1000000

/-- If all primary routes use pure signs, every fringe holder costs at least the
number of tags which cannot fit in the other pure groups, at any core sizes. -/
theorem pureRouteFringe {K f c} (R:ProfileRoute K f c) (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f)
    (mix:∀s∈mixed K f c,R.n s=0) (extra:∀s∈unpairedCoreSigns K f c,R.n s=0):
    ((paired f).card-3*((pureSigns K f c).card-1))*(fringe K f c).card≤(actual K f c).x:=by
  classical
  let P:=pureSigns K f c
  let d:=(paired f).card-3*(P.card-1)
  have all:=R.toPacking.groupSum
  change (∑s∈labelsAll K f c,R.n s)=(tagged f c).card at all
  rw [sumParts,Finset.sum_eq_zero mix,Finset.sum_eq_zero extra,Nat.add_zero,Nat.add_zero,taggedCount ho] at all
  have per (s) (sm:s∈P):d≤R.n s:=by
    have cap:(∑j∈P.erase s,R.n j)≤(P.card-1)*3:=by
      have H:=Finset.sum_le_sum (s:=P.erase s) (fun j _=>R.toPacking.groupCapThree j)
      simpa only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem sm] using H
    have parts:=Finset.sum_erase_add P R.n sm
    change (∑j∈P,R.n j)=(paired f).card at all
    rw [all] at parts;dsimp only [d];omega
  have need:=(pureNeeds K ho pref c).2
  have ex:=R.totalCharges.2;rw [sumParts] at ex
  have ineq:=Finset.sum_le_sum (s:=P) (fun s sm=>Nat.mul_le_mul_right (v K f c s) (per s sm))
  rw [←Finset.mul_sum] at ineq
  have A: d*(fringe K f c).card≤d*∑s∈P,v K f c s:=Nat.mul_le_mul_left _ need
  have t:=A.trans ineq
  change (∑s∈P,R.n s*v K f c s)+_+_≤(actual K f c).x at ex
  exact t.trans (by omega)
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.pureRouteFringe
