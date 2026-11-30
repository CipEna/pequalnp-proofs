import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Route
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Slack
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10PencilForces
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core vertices near pureSigns unusedSigns
set_option maxHeartbeats 900000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {U : Finset (OperandId 20)}
    {D : Packing (tagged f c) (tagged f (!c)) U}
abbrev TightGroups (D : Packing (tagged f c) (tagged f (!c)) U) :=
  ∀s∈U,edges (tagged f c) (tagged f (!c))+6*U.card<4*(tagged f c).card+(D.group s).card
theorem holderUnique (r : LabelRoute K f c D) (tight : TightGroups D) {s b}
    (sm : s∈U) (bt : b∈tagged f c) (bs : b∈vertices K.A K.B s) : D.label b=s := by
  by_contra diff
  obtain ⟨p,pg,miss⟩:=D.outsiderMiss r.active sm (tight s sm) bt diff
  obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
  exact miss (r.contains p pt b bt (by rw [ps]; exact bs) (fun eq => diff (eq ▸ ps)))

theorem commonPureCarrier (r : LabelRoute K f c D) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (tight : TightGroups D) {big}
    (pool : freeFor K f c⊆insert big U) {b} (bt : b∈tagged f c) (coloring : D.label b∉pureSigns K f c) :
    b∈vertices K.A K.B big := by
  obtain ⟨j,jp,jf,jb⟩:=corePureSign K ho (taggedInCore ho pref c bt)
  have bv:=(Finset.mem_inter.mp jb).1
  rcases Finset.mem_insert.mp (pool jf) with eq|ju
  · exact eq ▸ bv
  · exact (coloring ((holderUnique r tight ju bt bv).symm ▸ jp)).elim

/-- On the marker's pencil cover, the common pure sign is blocked by the marker and one actual matched owner is blocked on the opposite shore. The remaining sign must be selected on its actual coordinate. -/
theorem otherGroupForces (r : LabelRoute K f c D) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (tight : TightGroups D) {big}
    (pool : freeFor K f c⊆insert big U) {s b} (sm : s∈U) (bt : b∈tagged f c)
    (other : D.label b≠s) (mixedB : D.label b∉pureSigns K f c) : PencilForces K b s := by
  obtain ⟨p,pg,miss⟩:=D.outsiderMiss r.active sm (tight s sm) bt other
  obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
  have bc:=mem_sameColor.mp (Finset.mem_filter.mp bt).1
  have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have mc:=mem_sameColor.mp (Finset.mem_filter.mp (D.mates p pt)).1
  have bBig:=commonPureCarrier r ho pref tight pool bt mixedB
  have self : b∉nearCover b:=fun h => (mem_nearCover.mp h).elim (fun t => t.2 rfl) (plane.loopless.irrefl _)
  refine ⟨p,mem_nearCover.mpr (Or.inl ⟨pc.trans bc.symm,fun e => other (e ▸ ps)⟩),?_⟩
  intro j jp fits
  by_cases ow : j=f p
  · have mh : D.mate p∈vertices K.A K.B j:=by rw [ow,←r.same p pt]; exact (ho _).1
    have adj := (mem_nearCover.mp (fits mh)).resolve_left (fun z => negFlip c (mc.symm.trans (z.1.trans bc)))
    exact (miss (near_mem.mpr adj.symm)).elim
  · rcases Finset.mem_insert.mp (pool (r.only p pt j jp ow)) with eq|ju
    · exact (self (fits (eq ▸ bBig))).elim
    · exact (holderUnique r tight ju pt (mem_positions.mp jp)).symm.trans ps

/-- A common pencil can force several distinct signs at once, hence they must occupy distinct physical coordinates. -/
theorem forcedAxes (r : LabelRoute K f c D) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (tight : TightGroups D) {big}
    (pool : freeFor K f c⊆insert big U) {b} (bt : b∈tagged f c) (mixedB : D.label b∉pureSigns K f c) :
    Set.InjOn (fun i : OperandId 20 => i.1) (U.erase (D.label b) : Set (OperandId 20)) := by
  intro s sm t tm ax
  obtain ⟨sb,su⟩:=Finset.mem_erase.mp sm; obtain ⟨tb,tu⟩:=Finset.mem_erase.mp tm
  exact forcedCompatible K (otherGroupForces r ho pref tight pool su bt sb.symm mixedB)
    (otherGroupForces r ho pref tight pool tu bt tb.symm mixedB) ax

theorem markerDegree (r : LabelRoute K f c D) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (tight : TightGroups D) {big}
    (pool : freeFor K f c⊆insert big U) {s q} (sm : s∈U) (qs : q∈vertices K.A K.B s)
    (qc : color q≠c) (mu : Nat) (groups : ∀j∈U,(mu≤(D.group j).card)) :
    mu*((U \ pureSigns K f c).erase s).card≤degree (tagged f c) q := by
  classical
  let W:=(U \ pureSigns K f c).erase s
  let L:=W.biUnion D.group
  have sub : L⊆tagged f c:=by
    intro b bm; obtain ⟨j,_,bj⟩:=Finset.mem_biUnion.mp bm; exact (Finset.mem_filter.mp bj).1
  have forced (b) (bm : b∈L) : PencilForces K b s:=by
    obtain ⟨j,jw,bj⟩:=Finset.mem_biUnion.mp bm
    obtain ⟨ne,ju⟩:=Finset.mem_erase.mp jw; obtain ⟨_,jp⟩:=Finset.mem_sdiff.mp ju
    obtain ⟨bt,bl⟩:=Finset.mem_filter.mp bj
    exact otherGroupForces r ho pref tight pool sm bt (bl ▸ ne) (bl ▸ jp)
  have h:=forcedMarkers K qs qc (Finset.filter_subset _ _ : tagged f c⊆sameColor c) L sub forced
  change L.card≤degree (tagged f c) q at h
  have dis : (W : Set (OperandId 20)).PairwiseDisjoint D.group:=by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr (fun x xi xj => ne ((Finset.mem_filter.mp xi).2.symm.trans (Finset.mem_filter.mp xj).2))
  have eq : L.card=∑j∈W,(D.group j).card:=Finset.card_biUnion dis
  have lower:=Finset.sum_le_sum (s:=W) (fun j jw => groups j (Finset.mem_sdiff.mp (Finset.mem_erase.mp jw).2).1)
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm W.card] at lower
  exact lower.trans (eq ▸ h)
end Cached8101.Cross
#print axioms Cached8101.Cross.forcedAxes
#print axioms Cached8101.Cross.markerDegree

