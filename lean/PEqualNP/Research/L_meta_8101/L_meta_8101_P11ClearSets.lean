import PEqualNP.Research.L_meta_8101.L_meta_8101_P11FreeRoute
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 600000
namespace FreeRoute
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {R : ProfileRoute K f c} (F : FreeRoute K f c R)
def group (s : OperandId 20) := (tagged f c).filter fun p => F.label p=s
noncomputable abbrev t (s) := (F.group s).card
noncomputable def G (K : Candidate) (f : V→OperandId 20) (c s) :=
  clearOf (tagHeld K f c s) (fringe K f (!c))
noncomputable def B (K : Candidate) (f : V→OperandId 20) (c s) :=
  clearOf (fringeHeld K f c s) (fringe K f (!c))
noncomputable abbrev g (K : Candidate) (f : V→OperandId 20) (c s) := (G K f c s).card
noncomputable abbrev b (K : Candidate) (f : V→OperandId 20) (c s) := (B K f c s).card

theorem clearSub {A D Z : Finset V} (sub : A⊆D) : clearOf A Z⊆clearOf D Z:=fun _ qm =>
  Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp qm).1,(Finset.mem_sdiff.mp qm).2⟩
theorem inHeld (s) : F.group s⊆tagHeld K f c s:=by
  intro p pg; obtain ⟨pt,eq⟩:=Finset.mem_filter.mp pg
  exact Finset.mem_inter.mpr ⟨pt,eq ▸ F.holds p pt⟩
theorem count (ho : ∀v,Owns K.A K.B v (f v)) : ∑s∈freeFor K f c,F.t s=(paired f).card:=by
  classical
  have map : (tagged f c : Set V).MapsTo F.label ↑(freeFor K f c):=fun p pt => F.labels p pt
  have eq : (∑s∈freeFor K f c,F.t s)=(tagged f c).card:=by
    simpa [t,group] using (Finset.sum_fiberwise_of_maps_to map (fun _ => (1:Nat)))
  exact eq.trans (taggedCount ho c)
theorem clearBounds (K : Candidate) (f : V→OperandId 20) (c) (s) :
    g K f c s≤ProfileRoute.h K f c s ∧ b K f c s≤ProfileRoute.v K f c s ∧
    ProfileRoute.h K f c s≤g K f c s+edges (tagged f c) (fringe K f (!c)) ∧
    ProfileRoute.v K f c s≤b K f c s+edges (fringe K f c) (fringe K f (!c)) := by
  have l:=missedCost (tagHeld K f c s) (fringe K f (!c))
  have z:=missedCost (fringeHeld K f c s) (fringe K f (!c))
  have m:=edgesMono (Finset.inter_subset_left : tagHeld K f c s⊆tagged f c) (Finset.Subset.refl (fringe K f (!c)))
  have m':=edgesMono (Finset.inter_subset_left : fringeHeld K f c s⊆fringe K f c) (Finset.Subset.refl (fringe K f (!c)))
  exact ⟨Finset.card_le_card Finset.sdiff_subset,Finset.card_le_card Finset.sdiff_subset,
    l.trans (Nat.add_le_add_left m _),z.trans (Nat.add_le_add_left m' _)⟩

theorem forces (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {s p q} (pg : p∈F.group s) (qc : q∈G K f c s∪B K f c s) (ne : q≠p) :
    q∈near (R.toPacking.mate p):=by
  obtain ⟨pt,eq⟩:=Finset.mem_filter.mp pg
  rcases Finset.mem_union.mp qc with clear|clear
  · obtain ⟨hit,miss⟩:=Finset.mem_sdiff.mp clear
    obtain ⟨qt,qs⟩:=Finset.mem_inter.mp hit
    exact F.clear p pt q (Finset.mem_sdiff.mpr ⟨taggedInCore ho pref c qt,miss⟩) (by change q∈vertices K.A K.B (F.label p); rwa [eq]) ne
  · obtain ⟨hit,miss⟩:=Finset.mem_sdiff.mp clear
    obtain ⟨qu,qs⟩:=Finset.mem_inter.mp hit
    exact F.clear p pt q (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp qu).1,miss⟩) (by change q∈vertices K.A K.B (F.label p); rwa [eq]) ne
theorem pureCover (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) :
    (paired f).card≤(∑s∈pureSigns K f c,g K f c s)+edges (tagged f c) (fringe K f (!c)) ∧
    (fringe K f c).card≤(∑s∈pureSigns K f c,b K f c s)+edges (fringe K f c) (fringe K f (!c)) := by
  classical
  have cover (T : Finset V) (sub : T⊆core K.A K.B c) :
      T.card≤(∑s∈pureSigns K f c,(clearOf (T∩vertices K.A K.B s) (fringe K f (!c))).card)+edges T (fringe K f (!c)):=by
    have inc : clearOf T (fringe K f (!c))⊆(pureSigns K f c).biUnion (fun s => clearOf (T∩vertices K.A K.B s) (fringe K f (!c))):=by
      intro p pm; obtain ⟨pt,miss⟩:=Finset.mem_sdiff.mp pm
      obtain ⟨s,sp,_,hit⟩:=corePureSign K ho (sub pt)
      exact Finset.mem_biUnion.mpr ⟨s,sp,Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨pt,(Finset.mem_inter.mp hit).1⟩,miss⟩⟩
    exact (missedCost T _).trans (Nat.add_le_add_right ((Finset.card_le_card inc).trans Finset.card_biUnion_le) _)
  exact ⟨(taggedCount ho c).symm.le.trans (cover _ (taggedInCore ho pref c)),cover _ Finset.sdiff_subset⟩
end FreeRoute
end Cached8101.Cross
#print axioms Cached8101.Cross.FreeRoute.pureCover

