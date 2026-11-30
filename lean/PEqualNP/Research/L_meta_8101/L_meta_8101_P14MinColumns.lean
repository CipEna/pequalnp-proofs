import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneOrbitNorm10
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCoordinates
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossMoments
namespace Cached8101.Plane21
set_option maxHeartbeats 1100000

def deg (P:Finset F) (l:F):=(P.filter fun p=>inc p l).card
def mass (P B:Finset F):=∑l∈B,deg P l
def lo (P:Finset F) (t:Nat):=Finset.univ.filter (fun l=>deg P l<t)
def pool (P:Finset F) (t:Nat):=Finset.univ.filter (fun l=>deg P l≤t)
def deficit (P:Finset F) (t:Nat):=∑l:F,(t-deg P l)

theorem threshold {P B:Finset F} {t:Nat} (n:B.card=10) (cost:mass P B=15)
    (opt:15+deficit P t≤10*t):lo P t⊆B ∧ B⊆pool P t:=by
  let E:=Finset.univ\B
  have each (l:F):deg P l+(t-deg P l)=t+(deg P l-t):=by omega
  have sum:=Finset.sum_congr (s₁:=B) rfl (fun l _=>each l)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,n] at sum
  have add:=Finset.sum_sdiff (f:=fun l=>t-deg P l) (Finset.subset_univ B)
  change (∑l∈E,(t-deg P l))+(∑l∈B,(t-deg P l))=deficit P t at add
  change (∑l∈B,deg P l)=15 at cost
  have zero:(∑l∈E,(t-deg P l))=0 ∧ (∑l∈B,(deg P l-t))=0:=by omega
  constructor
  · intro l lm;by_contra absent
    have lt:deg P l<t:=(Finset.mem_filter.mp lm).2
    have le:=Finset.single_le_sum (f:=fun j=>t-deg P j) (s:=E) (fun _ _=>Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l,absent⟩)
    omega
  · intro l lm
    have le:=Finset.single_le_sum (f:=fun j=>deg P j-t) (fun _ _=>Nat.zero_le _) lm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

def ColumnCheck (P:Finset F) (t:Nat) (options:List Nat):Prop:=
  15+deficit P t≤10*t ∧
  ∀R∈(pool P t\lo P t).powersetCard (10-(lo P t).card),mass P (R∪lo P t)=15 → ∃m∈options,pts m=R∪lo P t
instance (P t options):Decidable (ColumnCheck P t options):=by unfold ColumnCheck;infer_instance

theorem columns {P B:Finset F} {t opts} (test:ColumnCheck P t opts) (n:B.card=10) (cost:mass P B=15):
    ∃m∈opts,B=pts m:=by
  obtain ⟨sub,inc⟩:=threshold n cost test.1
  let R:=B\lo P t
  have rs:R⊆pool P t\lo P t:=Finset.sdiff_subset_sdiff_left _ inc
  have sz:R.card=10-(lo P t).card:=by rw [Finset.card_sdiff_of_subset sub,n]
  have eq:R∪lo P t=B:=Finset.sdiff_union_of_subset sub
  obtain ⟨m,mm,ok⟩:=test.2 R (Finset.mem_powersetCard.mpr ⟨rs,sz⟩) (eq ▸ cost)
  exact ⟨m,mm,eq.symm.trans ok.symm⟩
end Cached8101.Plane21
#print axioms Cached8101.Plane21.columns
