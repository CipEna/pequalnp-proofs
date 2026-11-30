import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CleanZones
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near pureSigns unusedSigns
set_option maxHeartbeats 500000
noncomputable section
open Classical
def extendsProfile (K : Candidate) (f : V→OperandId 20) (c : Bool) (p q : V) :=
  ∀s∈pureSigns K f c,p∈vertices K.A K.B s → q∈vertices K.A K.B s

theorem profilePencil (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c p m}
    (tag : p∈cleanTags K f c) (mc : color m=(!c)) (eq : f m=f p)
    {Y : Finset V} (sub : Y⊆clean K f c)
    (same : ∀s∈pureSigns K f c,p∈vertices K.A K.B s → Y⊆vertices K.A K.B s) :
    Y.erase p⊆near m ∩ core K.A K.B c := by
  classical
  obtain ⟨pt,pc⟩ := cleanTaggedMembers ho pref tag
  have col : color p=c := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  intro q qm
  obtain ⟨qp,qy⟩ := Finset.mem_erase.mp qm
  have qc := sub qy
  have qd := (cleanMembers qc).1
  obtain ⟨s,sp,om⟩ := localOmission K col qd qp
  by_cases so : s=f p
  · exact Finset.mem_inter.mpr ⟨omissionPencil mc (so ▸ eq ▸ (ho m).1) om,qd⟩
  rcases Finset.mem_union.mp (backupSignDestination K ho pref col (mem_positions.mp sp) so) with sf|own
  · have np : s∉pureSigns K f c := fun sm => omissionAbsent om (same s sm (mem_positions.mp sp) qy)
    exact (noMarkedDeletion pc qc (Finset.mem_sdiff.mpr ⟨sf,np⟩) (mem_positions.mp sp) om).elim
  · obtain ⟨u,um,us⟩ := Finset.mem_image.mp own
    have ucol := (coreMem.mp (Finset.mem_sdiff.mp um).1).1
    have qu := omissionPencil ucol (us ▸ (ho u).1) om
    exact ((cleanMembers qc).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u,um,Finset.mem_inter.mpr ⟨qu,qd⟩⟩))).elim

/-- For any two clean tagged vertices, at most one other surviving vertex
contains both pure signatures. The two distinct actual partner pencils
would otherwise have two distinct common points. -/
def PairProfile (K : Candidate) (f : V→OperandId 20) (c : Bool) : Prop :=
  ∀p∈cleanTags K f c,∀r∈cleanTags K f c,p≠r →
    ((clean K f c).filter fun q => q≠p ∧ q≠r ∧ extendsProfile K f c p q ∧ extendsProfile K f c r q).card≤1
theorem pairProfileOf (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c) : PairProfile K f c := by
  classical
  intro p pt r rt pr
  let Y := (clean K f c).filter fun q => q≠p ∧ q≠r ∧ extendsProfile K f c p q ∧ extendsProfile K f c r q
  change Y.card≤1
  obtain ⟨m,mc,mp,_⟩ := tagPartner ho (cleanTaggedMembers ho pref pt).1
  obtain ⟨n,nc,nr,_⟩ := tagPartner ho (cleanTaggedMembers ho pref rt).1
  have distinct : m≠n := by
    intro h
    have pc := (coreMem.mp (cleanMembers (cleanTaggedMembers ho pref pt).2).1).1
    have rc := (coreMem.mp (cleanMembers (cleanTaggedMembers ho pref rt).2).1).1
    exact pr (sameOwnerInjective ho (pc.trans rc.symm) (mp.symm.trans ((congrArg f h).trans nr)))
  have info {q} (qm : q∈Y) : q∈clean K f c ∧ q≠p ∧ q≠r ∧ extendsProfile K f c p q ∧ extendsProfile K f c r q := Finset.mem_filter.mp qm
  have yp := profilePencil K ho pref pt mc mp (Y:=Y) (fun _ h => (info h).1)
    (fun s sm ps _ h => (info h).2.2.2.1 s sm ps)
  have yr := profilePencil K ho pref rt nc nr (Y:=Y) (fun _ h => (info h).1)
    (fun s sm rs _ h => (info h).2.2.2.2 s sm rs)
  have sub : Y⊆near m ∩ near n := fun _ h => Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (yp (Finset.mem_erase.mpr ⟨(info h).2.1,h⟩))).1,
     (Finset.mem_inter.mp (yr (Finset.mem_erase.mpr ⟨(info h).2.2.1,h⟩))).1⟩
  exact (Finset.card_le_card sub).trans (commonSmall m n distinct)
end
end Cached8101.Cross
#print axioms Cached8101.Cross.pairProfileOf
