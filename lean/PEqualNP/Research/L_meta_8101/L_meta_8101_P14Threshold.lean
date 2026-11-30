import PEqualNP.Research.L_meta_8101.L_meta_8101_P14MinColumns
namespace Cached8101.Plane21
theorem thresholdFloor {P B:Finset F} {t:Nat} (n:B.card=10) (cost:mass P B=15):10*t≤15+deficit P t:=by
  let E:=Finset.univ\B
  have each (l:F):deg P l+(t-deg P l)=t+(deg P l-t):=by omega
  have sum:=Finset.sum_congr (s₁:=B) rfl (fun l _=>each l)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,n] at sum
  have add:=Finset.sum_sdiff (f:=fun l=>t-deg P l) (Finset.subset_univ B)
  change (∑l∈E,(t-deg P l))+(∑l∈B,(t-deg P l))=deficit P t at add
  change (∑l∈B,deg P l)=15 at cost
  omega
end Cached8101.Plane21
