import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Charge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15PrimaryHist
namespace Cached8101.Cross.Packing
open PrimaryHist
attribute [local irreducible] near
set_option maxHeartbeats 1000000
variable {T M:Finset V} {J:Finset (OperandId 20)} (D:Packing T M J)
theorem eightThree (tc:T.card=8) (jc:J.card=3):
    (∑s∈J,(D.group s).card*((D.group s).card-1))=14 ∧ ∀s∈J,2≤(D.group s).card:=by
  let n:=fun s=>(D.group s).card
  obtain ⟨s,m,e⟩:=totals J n (fun i _ => D.groupCapThree i)
  have incl:=listed (hist J n)
  rw [s,jc] at incl
  rw [D.groupSum,tc] at m
  have check:∀h∈all 3,h.mass=8 → h.energy=14 ∧ h.low=2:=by decide +kernel
  obtain ⟨a,b⟩:=check _ incl m
  exact ⟨e.symm.trans a, fun i im=>b ▸ lowLe (n:=n) im⟩

theorem outVec {p} (pt:p∈T):
    (D.group (D.label p)).erase p⊆T.filter (fun q=>q∈near (D.mate p)):=by
  intro q qm
  obtain ⟨ne,g⟩:=Finset.mem_erase.mp qm
  obtain ⟨qt,eq⟩:=Finset.mem_filter.mp g
  exact Finset.mem_filter.mpr ⟨qt,D.cross p pt q qt eq.symm ne⟩

/-- In a saturated packing, every neighbor of a used mate is forced
by the other tags assigned its paired vertex's label. -/
theorem saturated {p} (pt:p∈T)
    (sat:edges T M≤∑s∈J,(D.group s).card*((D.group s).card-1)):
    T.filter (fun q=>q∈near (D.mate p))=(D.group (D.label p)).erase p:=by
  classical
  let n:=fun s=>(D.group s).card
  have pg {q} (qm:q∈T):q∈D.group (D.label q):=Finset.mem_filter.mpr ⟨qm,rfl⟩
  have lower (q) (qm:q∈T):n (D.label q)-1≤degree T (D.mate q):=by
    have v:=D.groupOut (pg qm);change _≤_ at v;dsimp only [n];omega
  have map:(T:Set V).MapsTo D.label ↑J:=fun q qt=>D.labels q qt
  have sum:(∑q∈T,(n (D.label q)-1))=∑s∈J,n s*(n s-1):=by
    rw [←Finset.sum_fiberwise_of_maps_to map]
    refine Finset.sum_congr rfl (fun s _=>?_);change (∑q∈D.group s,(n (D.label q)-1))=_
    calc
      _ = (∑_q∈D.group s,(n s-1)):=Finset.sum_congr rfl (fun q qm=>by rw [(Finset.mem_filter.mp qm).2])
      _ = _ :=by simp only [Finset.sum_const,smul_eq_mul];rfl
  have upper:(∑q∈T,degree T (D.mate q))≤edges T M:=by
    unfold edges;rw [←Finset.sum_image D.unique]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr D.mates)
  have tight:degree T (D.mate p)≤n (D.label p)-1:=by
    by_contra! lt
    have strict:=Finset.sum_lt_sum lower ⟨p,pt,lt⟩
    rw [sum] at strict
    exact (not_lt_of_ge (upper.trans sat)) strict
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (D.outVec pt)
  rw [Finset.card_erase_of_mem (pg pt)]
  exact tight

theorem missesGroup (tc:T.card=8) (mc:M.card=8) (jc:J.card=3) (cost:edges T M≤14)
    {s r} (sm:s∈J) (rm:r∈M):∃q∈D.group s,q∉near r:=by
  obtain ⟨eq,le⟩:=D.eightThree tc jc
  have sub:T.image D.mate⊆M:=Finset.image_subset_iff.mpr D.mates
  have full:=Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn D.unique,tc,mc])
  obtain ⟨p,pt,rfl⟩:=Finset.mem_image.mp (show r∈T.image D.mate by rwa [full])
  have adj:=D.saturated pt (cost.trans_eq eq.symm)
  by_cases a:D.label p=s
  · refine ⟨p,Finset.mem_filter.mpr ⟨pt,a⟩,fun h=>?_⟩
    have y:=Finset.mem_filter.mpr ⟨pt,h⟩;rw [adj] at y
    exact (Finset.mem_erase.mp y).1 rfl
  · have some:=le s sm
    obtain ⟨q,qs⟩:=Finset.card_pos.mp (show 0<(D.group s).card by omega)
    refine ⟨q,qs,fun h=>?_⟩
    have y:=Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp qs).1,h⟩;rw [adj] at y
    exact a ((Finset.mem_filter.mp (Finset.mem_erase.mp y).2).2.symm.trans (Finset.mem_filter.mp qs).2)
end Cached8101.Cross.Packing
#print axioms Cached8101.Cross.Packing.missesGroup
