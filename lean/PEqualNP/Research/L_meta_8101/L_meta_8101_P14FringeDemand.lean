import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Anchor
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Charge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ValidRows
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open BlockBudget
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1100000

/-- A clear fringe vertex's pure label consumes a distinct tagged neighbor for
every clear tag carrying it. Each of the other pure labels serves at most three
clear tags, by the forbidden four-cycle. Sum over the actual clear fringe. -/
theorem fringeDemand (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (c:Bool) (empty:(mixed K f c).card=0):
    let D:=actual K f c
    ((fringe K f c).card-D.w)*((paired f).card-D.y-3*((pureSigns K f c).card-1))≤D.x:=by
  classical
  let A:=core K.A K.B c;let T:=tagged f c;let M:=tagged f (!c);let U:=fringe K f c;let Y:=fringe K f (!c)
  let P:=clearOf T Y;let F:=clearOf U Y;let J:=pureSigns K f c
  have pt:P⊆T:=Finset.sdiff_subset
  have fu:F⊆U:=Finset.sdiff_subset
  have ta:T⊆A:=taggedInCore ho pref c
  have ua:U⊆A:=Finset.sdiff_subset
  have ca {D:Finset V} (da:D⊆A):clearOf D Y⊆clearOf A Y:=by
    intro q h;obtain ⟨qm,clear⟩:=Finset.mem_sdiff.mp h;exact Finset.mem_sdiff.mpr ⟨da qm,clear⟩
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨G⟩:=anchorRoute K ho pref R (fun _=>∅) (fun _ _=>Finset.empty_subset _) (by
    intro p _ s sm;rw [Finset.card_eq_zero.mp empty] at sm;exact (Finset.notMem_empty _ sm).elim)
  have hit {p q} (qp:q∈clearOf A Y) (pr:p∈T) (label:G.lab p=G.lab q) (ne:q≠p):q∈near (R.toPacking.mate p):=by
    apply G.route p pr q (by simpa only [Finset.empty_union] using qp) _ ne
    change q∈vertices K.A K.B (G.lab p)
    rw [label];exact G.holds q (Finset.mem_sdiff.mp qp).1
  let W:Packing P M J:=⟨G.lab,R.toPacking.mate,fun p pm=>G.pure p (ta (pt pm)),
    fun p pm=>R.toPacking.mates p (pt pm),R.toPacking.unique.mono pt,fun p pm q qm eq ne=>hit (ca ta qm) (pt pm) eq ne⟩
  have tagMiss:=missedCost T Y
  have frMiss:=missedCost U Y
  let n:=(paired f).card-edges T Y-3*(J.card-1)
  have need (q) (qm:q∈F):n≤degree M q:=by
    let s:=G.lab q
    have sm:s∈J:=G.pure q (ua (fu qm))
    have sub:(W.group s).image W.mate⊆M.filter (fun y=>y∈near q):=by
      intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
      obtain ⟨pc,ps⟩:=Finset.mem_filter.mp pm
      have ne:q≠p:=fun eq=>(Finset.mem_sdiff.mp (fu qm)).2 (eq ▸ pt pc)
      exact Finset.mem_filter.mpr ⟨W.mates p pc,near_mem.mpr (near_mem.mp (hit (ca ua qm) (pt pc) ps ne)).symm⟩
    have cost:=Finset.card_le_card sub
    have gs:W.group s⊆P:=Finset.filter_subset _ _
    rw [Finset.card_image_of_injOn (W.unique.mono gs)] at cost
    change (W.group s).card≤degree M q at cost
    have rest:=Finset.sum_le_sum (s:=J.erase s) (fun j _ => W.groupCapThree j)
    simp only [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem sm] at rest
    have sum:=Finset.sum_erase_add (s:=J) (fun j=>(W.group j).card) sm
    rw [W.groupSum] at sum
    have count:T.card=(paired f).card:=taggedCount ho c
    change T.card≤P.card+edges T Y at tagMiss
    dsimp only [n];omega
  have total:=Finset.sum_le_sum (s:=F) need
  simp only [Finset.sum_const,smul_eq_mul] at total
  have upper:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q=>degree M q) fu (fun _ _ _=>Nat.zero_le _)
  change _≤edges M U at upper
  have floor:U.card-edges U Y≤F.card:=by change U.card≤F.card+edges U Y at frMiss;omega
  change (U.card-edges U Y)*n≤edges U M
  exact ((Nat.mul_le_mul_right n floor).trans (total.trans upper)).trans_eq (symmetric M U)
end Cached8101.Cross
#print axioms Cached8101.Cross.fringeDemand

