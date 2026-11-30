import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Fringe
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1500000
theorem incGrid (X Y:Finset V):incidenceSet X Y⊆X ×ˢ Y:=by
  rintro ⟨p,l⟩ m
  obtain ⟨pm,lm,_⟩:=memInc.mp m
  exact Finset.mem_product.mpr ⟨pm,lm⟩
theorem edgeProduct (X Y:Finset V):edges X Y≤X.card*Y.card:=by
  simpa only [incidenceCount,Finset.card_product] using Finset.card_le_card (incGrid X Y)
theorem fourCycleCap {X Y:Finset V} (a:X.card=2) (b:Y.card=2):edges X Y≤3:=by
  by_contra! h
  have eq:=Finset.eq_of_subset_of_card_le (incGrid X Y) (by rw [Finset.card_product,incidenceCount,a,b];omega)
  obtain ⟨p,q,pq,yp⟩:=Finset.card_eq_two.mp b
  have full (u) (um:u∈X) (v) (vm:v∈Y):u∈near v:=(memInc.mp (eq.ge (Finset.mem_product.mpr ⟨um,vm⟩))).2.2
  have sub:X⊆near p∩near q:=fun u um=>Finset.mem_inter.mpr ⟨full u um p (by simp [yp]),full u um q (by simp [yp])⟩
  have lim:=(Finset.card_le_card sub).trans (commonSmall p q pq)
  omega
namespace FringeView
variable {T M U Y} (F:FringeView T M U Y)
noncomputable def targets:=(F.D.group F.low).image F.D.mate
theorem targetCard:F.targets.card=F.D.n F.low:=Finset.card_image_of_injOn (fun i im j jm=>F.D.inj (Finset.mem_filter.mp im).1 (Finset.mem_filter.mp jm).1)
theorem targetSub:F.targets⊆M:=fun _ h=>by
  obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp h
  exact F.D.onto.le (Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp pm).1,rfl⟩)
theorem targetEdge {u m} (um:u∈clearOf U Y) (mm:m∈F.targets):u∈near m:=by
  obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp mm
  exact F.hits p pm u um
theorem lowCap (uc:(clearOf U Y).Nonempty) (cap:∀u∈U,degree M u≤3): F.D.n F.low≤3:=by
  obtain ⟨u,um⟩:=uc
  have sub:F.targets⊆M.filter fun v=>v∈near u:=fun v vm=>Finset.mem_filter.mpr ⟨F.targetSub vm,near_mem.mpr (near_mem.mp (F.targetEdge um vm)).symm⟩
  exact F.targetCard ▸ (Finset.card_le_card sub).trans (cap u (Finset.mem_sdiff.mp um).1)
theorem highCap (p:0<F.D.a F.high) (cap:∀u∈T,degree M u≤3):F.D.n F.high≤4:=by
  obtain ⟨u,um⟩:=Finset.card_pos.mp p
  obtain ⟨uc,lab⟩:=Finset.mem_filter.mp um
  have lim:=(F.D.rowMin u (F.D.clean uc)).trans (cap u (F.D.clean uc))
  simp only [Assigned.rmin,uc,ite_true,show F.D.lab u=F.high from lab] at lim
  omega
theorem spend (uc:(clearOf U Y).Nonempty):
    F.D.n F.low*((clearOf U Y).card-1)+M.card≤edges U M+(clearOf M U).card:=by
  classical
  let S:=F.targets;let N:=M\clearOf M U
  have ns:N⊆M:=Finset.sdiff_subset
  have ss:S⊆N:=by
    intro v vm
    obtain ⟨p,pg,eq⟩:=Finset.mem_image.mp vm
    obtain ⟨pt,pl⟩:=Finset.mem_filter.mp pg
    exact Finset.mem_sdiff.mpr ⟨F.targetSub vm,eq ▸ F.dirtyMate uc p pt pl⟩
  have each {m} (mm:m∈S):(clearOf U Y).card≤degree U m:=Finset.card_le_card
    (fun u um=>Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp um).1,F.targetEdge um mm⟩)
  have one {m} (mm:m∈N):1≤degree U m:=by
    have hm:=Finset.mem_sdiff.mp mm
    have found:m∈U.biUnion near:=by by_contra no; exact hm.2 (Finset.mem_sdiff.mpr ⟨hm.1,no⟩)
    obtain ⟨u,um,h⟩:=Finset.mem_biUnion.mp found
    exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨um,near_mem.mpr (near_mem.mp h).symm⟩⟩
  have v:=Finset.sum_le_sum (s:=S) (fun m mm=>each mm)
  have w:=Finset.sum_le_sum (s:=N\S) (fun m mm=>one (Finset.mem_sdiff.mp mm).1)
  rw [Finset.sum_const,smul_eq_mul] at v
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at w
  have sum:=Finset.sum_sdiff (f:=degree U) ss
  have rem:=Finset.card_sdiff_add_card_eq_card ss
  have bound:=edgesMono (Finset.Subset.refl U) ns
  have inside:=Finset.card_sdiff_add_card_eq_card (show clearOf M U⊆M from Finset.sdiff_subset)
  have positive:=Finset.card_pos.mpr uc
  have cost:S.card*((clearOf U Y).card-1)+S.card=S.card*(clearOf U Y).card:=by rw [←Nat.mul_succ];congr 1;omega
  change N.card+(clearOf M U).card=M.card at inside
  change (∑m∈N, degree U m)≤edges U M at bound
  rw [←F.targetCard]
  change S.card*(_-1)+M.card≤_
  omega
theorem doubleWire (G:FringeView M T Y U) (a:(clearOf U Y).Nonempty) (b:(clearOf Y U).Nonempty):
  F.D.wires.card+G.D.wires.card≤edges T M+edges (F.D.clearGroup F.high) (G.D.clearGroup G.high):=by
  have x:=F.D.overlap G.D (s:=F.low) (t:=G.low) (fun p pt ps=>G.clear ▸ F.dirtyMate a p pt ps) (fun p pt ps=>F.clear ▸ G.dirtyMate b p pt ps)
  rwa [F.rest,G.rest] at x
end FringeView
end Cached8101.Cross
#print axioms Cached8101.Cross.FringeView.spend

