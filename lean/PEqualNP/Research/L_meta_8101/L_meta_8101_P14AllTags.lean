import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FringeDemand
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Cell
namespace Cached8101.Cross
open SixCore (core taggedInCore)
open BlockBudget
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 900000

theorem allTagDemand (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (c:Bool) (empty:(mixed K f c).card=0) (few:(actual K f c).y≤2):
    let D:=actual K f c
    ((fringe K f c).card-D.w)*((paired f).card-3*((pureSigns K f c).card-1))≤D.x:=by
  classical
  let A:=core K.A K.B c;let T:=tagged f c;let M:=tagged f (!c);let U:=fringe K f c;let Y:=fringe K f (!c)
  let P:=clearOf T Y;let F:=clearOf U Y;let J:=pureSigns K f c
  have ta:T⊆A:=taggedInCore ho pref c
  have ua:U⊆A:=Finset.sdiff_subset
  have pt:P⊆T:=Finset.sdiff_subset
  have fu:F⊆U:=Finset.sdiff_subset
  have ca {B:Finset V} (ba:B⊆A):clearOf B Y⊆clearOf A Y:=by
    intro q h;obtain ⟨qm,cl⟩:=Finset.mem_sdiff.mp h;exact Finset.mem_sdiff.mpr ⟨ba qm,cl⟩
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨G⟩:=anchorRoute K ho pref R (fun _=>∅) (fun _ _=>Finset.empty_subset _) (by
    intro p _ s sm;rw [Finset.card_eq_zero.mp empty] at sm;exact (Finset.notMem_empty _ sm).elim)
  have hit {p q} (pr:p∈T) (qc:q∈clearOf A Y) (eq:G.lab p=G.lab q) (ne:q≠p):q∈near (R.toPacking.mate p):=by
    apply G.route p pr q (by simpa only [Finset.empty_union] using qc) _ ne
    change q∈vertices K.A K.B (G.lab p);rw [eq];exact G.holds q (Finset.mem_sdiff.mp qc).1
  let cut (B:Finset V) (s:OperandId 20):=B.filter fun q=>G.lab q=s
  have miss:=missedCost T Y
  change T.card≤P.card+edges T Y at miss
  change edges T Y≤2 at few
  have gap:(T\P).card≤2:=by rw [Finset.card_sdiff_of_subset pt];omega
  have cap (s): (cut T s).card≤3:=by
    let W:=cut T s;let B:=cut P s
    have clean:AnchorCell W B M:=⟨R.toPacking.mate,fun p pm=>R.toPacking.mates p (Finset.mem_filter.mp pm).1,
      R.toPacking.unique.mono (Finset.filter_subset _ _),by
        intro q qc p pc ne
        obtain ⟨qp,ql⟩:=Finset.mem_filter.mp qc;obtain ⟨pr,pl⟩:=Finset.mem_filter.mp pc
        exact hit pr (ca ta qp) (pl.trans ql.symm) ne⟩
    have sub:B⊆W:=by intro q qm;obtain ⟨qp,ql⟩:=Finset.mem_filter.mp qm;exact Finset.mem_filter.mpr ⟨pt qp,ql⟩
    have loss:W\B⊆T\P:=by
      intro q qm;obtain ⟨qw,no⟩:=Finset.mem_sdiff.mp qm;obtain ⟨qt,ql⟩:=Finset.mem_filter.mp qw
      exact Finset.mem_sdiff.mpr ⟨qt,fun qp=>no (Finset.mem_filter.mpr ⟨qp,ql⟩)⟩
    have lost:=(Finset.card_le_card loss).trans gap
    rw [Finset.card_sdiff_of_subset sub] at lost
    change W.card≤3;by_contra! four
    have lim:=clean.heavy four;omega
  have total:∑s∈J,(cut T s).card=T.card:=by
    have map:(T:Set V).MapsTo G.lab ↑J:=fun p pm=>G.pure p (ta pm)
    simpa [cut] using (Finset.sum_fiberwise_of_maps_to map (fun _=>(1:Nat)))
  let n:=(paired f).card-3*(J.card-1)
  have need (q) (qm:q∈F):n≤degree M q:=by
    let s:=G.lab q;have sm:s∈J:=G.pure q (ua (fu qm))
    have sub:(cut T s).image R.toPacking.mate⊆M.filter fun y=>y∈near q:=by
      intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym;obtain ⟨pr,ps⟩:=Finset.mem_filter.mp pm
      have ne:q≠p:=fun eq=>(Finset.mem_sdiff.mp (fu qm)).2 (eq ▸ pr)
      exact Finset.mem_filter.mpr ⟨R.toPacking.mates p pr,near_mem.mpr (near_mem.mp (hit pr (ca ua qm) ps ne)).symm⟩
    have cost:=Finset.card_le_card sub
    have cs:cut T s⊆T:=Finset.filter_subset _ _
    rw [Finset.card_image_of_injOn (R.toPacking.unique.mono cs)] at cost
    change (cut T s).card≤degree M q at cost
    have rest:=Finset.sum_le_sum (s:=J.erase s) (fun j _ =>cap j)
    simp only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem sm] at rest
    have sum:=Finset.sum_erase_add (s:=J) (fun j=>(cut T j).card) sm
    rw [total] at sum;have k:T.card=(paired f).card:=taggedCount ho c
    dsimp only [n];omega
  have tot:=Finset.sum_le_sum (s:=F) need
  simp only [Finset.sum_const,smul_eq_mul] at tot
  have upper:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q=>degree M q) fu (fun _ _ _=>Nat.zero_le _)
  change _≤edges M U at upper
  have frMiss:=missedCost U Y
  change U.card≤F.card+edges U Y at frMiss
  change (U.card-edges U Y)*n≤edges U M
  exact ((Nat.mul_le_mul_right n (show U.card-edges U Y≤F.card by omega)).trans (tot.trans upper)).trans_eq (symmetric M U)
end Cached8101.Cross
#print axioms Cached8101.Cross.allTagDemand

