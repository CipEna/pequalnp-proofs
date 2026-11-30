import PEqualNP.Research.L_meta_8101.L_meta_8101_TagBackupDestinations
namespace Cached8101.Cross
attribute [local irreducible] near vertices
set_option maxHeartbeats 650000
/-- A line- or point-pencil cover forces a sign if all available choices for one covered vertex equal that sign. -/
def PencilForces (K : Candidate) (b : V) (s : OperandId 20) : Prop :=
  ∃p∈nearCover b,∀j∈positions K.A K.B p,vertices K.A K.B j⊆nearCover b → j=s

theorem pencilChoices (K : Candidate) (b : V) :
    ∃X Y : Finset (Fin 20),Disjoint X Y ∧
      (∀s,PencilForces K b s → s∈chosen X Y) ∧ (∀s∈chosen X Y,vertices K.A K.B s⊆nearCover b) := by
  obtain ⟨X,Y,dis,rep⟩:=K.covers (nearCover b) (nearCovers b) (nearMinimal b)
  have hits (p) : Hits (chosen X Y) (positions K.A K.B p) ↔ p∈nearCover b:=by rw [chosen_hits,rep]
  have sub (s) (sm : s∈chosen X Y) : vertices K.A K.B s⊆nearCover b:=fun _ pm => (hits _).mp ⟨s,mem_positions.mpr pm,sm⟩
  refine ⟨X,Y,dis,?_,sub⟩
  rintro s ⟨p,pm,only⟩
  obtain ⟨j,jp,jm⟩:=(hits p).mpr pm
  exact only j jp (sub j jm) ▸ jm
theorem forcedCompatible (K : Candidate) {b s t} (hs : PencilForces K b s) (ht : PencilForces K b t)
    (axis : s.1=t.1) : s=t := by
  obtain ⟨X,Y,dis,all,_⟩:=pencilChoices K b
  exact chosen_compatible dis s (all s hs) t (all t ht) axis
theorem forcedCarrier (K : Candidate) {b s q} (hs : PencilForces K b s) (mem : q∈vertices K.A K.B s)
    (diff : color q≠color b) : q∈near b := by
  obtain ⟨X,Y,_,all,sub⟩:=pencilChoices K b
  exact near_mem.mpr ((mem_nearCover.mp (sub s (all s hs) mem)).resolve_left (fun h => diff h.1))
theorem forcedMarkers (K : Candidate) {s q c B} (mem : q∈vertices K.A K.B s) (qc : color q≠c)
    (bp : B⊆sameColor c) (L : Finset V) (lb : L⊆B) (forced : ∀b∈L,PencilForces K b s) :
    L.card≤(B.filter (fun b => b∈near q)).card := by
  apply Finset.card_le_card; intro b bm
  have h:=forcedCarrier K (forced b bm) mem (fun e => qc (e.trans (mem_sameColor.mp (bp (lb bm)))))
  exact Finset.mem_filter.mpr ⟨lb bm,near_mem.mpr (near_mem.mp h).symm⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.pencilChoices
#print axioms Cached8101.Cross.forcedMarkers

