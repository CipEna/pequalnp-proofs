import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Residual
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Index
namespace Cached8101.Cross.Chart
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices
set_option maxHeartbeats 750000
variable {f : V→OperandId 20} {c : Bool} {I : Finset V}
theorem liveDemand (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {L : Finset V} (li : L⊆I) (ind : ∀i∈L,∀j∈L,¬C.recip i j) :
    L.card≤(liveLabels K f c).card+(unpairedVertices K f c).card := by
  obtain ⟨S,ss,n,hit⟩:=C.demands K ho pref li (Finset.empty_subset _) ind (by simp)
  have sub : S⊆liveLabels K f c ∪ unpairedCoreSigns K f c := by
    intro s sm
    rcases Finset.mem_union.mp (ss sm) with fr|other
    · obtain ⟨i,im,mem⟩:=(hit s sm).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨fr,fun h => Finset.disjoint_left.mp h mem (taggedInCore ho pref _ (C.taggedP i (li im)))⟩)
    · exact Finset.mem_union_right _ other
  have num:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have un : (unpairedCoreSigns K f c).card≤(unpairedVertices K f c).card:=Finset.card_image_le
  omega

theorem reciprocalCost (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    2*I.card≤edges (tagged f c) (tagged f (!c))+2*((liveLabels K f c).card+(unpairedVertices K f c).card) := by
  classical
  let D:=I.filter fun i => ∃j∈I,i<j ∧ C.recip i j
  have di : D⊆I:=Finset.filter_subset _ _
  let L:=I \ D
  have ind (i) (im : i∈L) (j) (jm : j∈L) (r : C.recip i j) : False := by
    obtain ⟨ii,id⟩:=Finset.mem_sdiff.mp im
    obtain ⟨ji,jd⟩:=Finset.mem_sdiff.mp jm
    rcases lt_or_gt_of_ne r.1 with lt|lt
    · exact id (Finset.mem_filter.mpr ⟨ii,j,ji,lt,r⟩)
    · exact jd (Finset.mem_filter.mpr ⟨ji,i,ii,lt,C.mutualSymm r⟩)
  have bound:=C.liveDemand K ho pref (Finset.sdiff_subset : L⊆I) ind
  have ex (i : V) : ∃j, i∈D → j∈I ∧ i<j ∧ C.recip i j:=by
    by_cases im : i∈D
    · obtain ⟨j,jm,lt,r⟩:=(Finset.mem_filter.mp im).2; exact ⟨j,fun _ => ⟨jm,lt,r⟩⟩
    · exact ⟨i,fun h => (im h).elim⟩
  choose j h using ex
  let u (i : V):=(C.p i,C.m (j i))
  let v (i : V):=(C.p (j i),C.m i)
  have injU : Set.InjOn u ↑D:=fun i im k km eq => C.injP (di im) (di km) (congrArg Prod.fst eq)
  have injV : Set.InjOn v ↑D:=fun i im k km eq => C.injM (di im) (di km) (congrArg Prod.snd eq)
  have dis : Disjoint (D.image u) (D.image v) := by
    apply Finset.disjoint_left.mpr
    intro x xu xv
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp xu
    obtain ⟨k,km,eq⟩:=Finset.mem_image.mp xv
    have fst := C.injP (h k km).1 (di im) (congrArg Prod.fst eq)
    have snd := C.injM (di km) (h i im).1 (congrArg Prod.snd eq)
    have l:=(h i im).2.1
    have r:=(h k km).2.1
    exact (lt_asymm (fst ▸ r)) (snd ▸ l)
  let H:=incidentPairs (tagged f c) (tagged f (!c))
  have into {s t} (si : s∈I) (ti : t∈I) (arc : C.arc s t) : (C.p s,C.m t)∈H :=
    Finset.mem_biUnion.mpr ⟨_,C.taggedM t ti,Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨C.taggedP s si,arc⟩,rfl⟩⟩
  have sub : D.image u∪D.image v⊆H:=Finset.union_subset
    (Finset.image_subset_iff.mpr fun i im => into (di im) (h i im).1 (h i im).2.2.2.1)
    (Finset.image_subset_iff.mpr fun i im => into (h i im).1 (di im) (h i im).2.2.2.2)
  have cost:=Finset.card_le_card sub
  change _≤(incidentPairs _ _).card at cost
  rw [pairsCard,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn injU,Finset.card_image_of_injOn injV] at cost
  have size : L.card+D.card=I.card:=Finset.card_sdiff_add_card_eq_card di
  change L.card≤_ at bound
  omega
end Cached8101.Cross.Chart
#print axioms Cached8101.Cross.Chart.reciprocalCost

