import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Exposed
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 600000

/-- Every label class forces an entire off-diagonal incidence matrix
between its tagged vertices and their distinct mates. -/
structure Packing (T M : Finset V) (J : Finset (OperandId 20)) where
  label : V→OperandId 20
  mate : V→V
  labels : ∀p∈T,label p∈J
  mates : ∀p∈T,mate p∈M
  unique : Set.InjOn mate ↑T
  cross : ∀p∈T,∀q∈T,label p=label q → q≠p → q∈near (mate p)

theorem actualPacking (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} {T Z : Finset V} (ts : T⊆tagged f c) (zs : Z⊆sameColor (!c))
    (apart : ∀q∈T,∀y∈Z,q∉near y) {J : Finset (OperandId 20)}
    (js : eligible K f c Z⊆J) : Nonempty (Packing T (tagged f (!c)) J) := by
  classical
  have ex (p : V) : ∃s m, p∈T → s∈J ∧ p∈vertices K.A K.B s ∧ m∈tagged f (!c) ∧
      f m=f p ∧ ∀q∈T,q∈vertices K.A K.B s → q≠p → q∈near m := by
    by_cases pt : p∈T
    · obtain ⟨s,sm,hit,m,mt,eq,all⟩ := exposedWitness K ho pref ts zs apart pt
      exact ⟨s,m,fun _ => ⟨js sm,hit,mt,eq,all⟩⟩
    · exact ⟨(0,false),p,fun h => (pt h).elim⟩
  choose s m h using ex
  have col {p} (pt : p∈T) := mem_sameColor.mp (Finset.mem_filter.mp (ts pt)).1
  refine ⟨⟨s,m,fun p pt => (h p pt).1,fun p pt => (h p pt).2.2.1,?_,?_⟩⟩
  · intro p pt q qt eq
    exact sameOwnerInjective ho ((col pt).trans (col qt).symm)
      ((h p pt).2.2.2.1.symm.trans ((congrArg f eq).trans (h q qt).2.2.2.1))
  · intro p pt q qt eq ne
    exact (h p pt).2.2.2.2 q qt (eq ▸ (h q qt).2.1) ne

namespace Packing
variable {T M : Finset V} {J : Finset (OperandId 20)} (D : Packing T M J)
def group (s : OperandId 20) := T.filter fun p => D.label p=s

theorem groupSum : ∑s∈J,(D.group s).card=T.card := by
  classical
  have map : (T : Set V).MapsTo D.label ↑J := fun x xm => D.labels x xm
  simpa [group] using (Finset.sum_fiberwise_of_maps_to map (fun _ => (1:Nat)))

theorem groupOut {s p} (pg : p∈D.group s) :
    (D.group s).card≤degree T (D.mate p)+1 := by
  obtain ⟨pt,lp⟩ := Finset.mem_filter.mp pg
  have sub : (D.group s).erase p⊆T.filter (fun q => q∈near (D.mate p)) := by
    intro q qm
    obtain ⟨ne,g⟩ := Finset.mem_erase.mp qm
    obtain ⟨qt,lq⟩ := Finset.mem_filter.mp g
    exact Finset.mem_filter.mpr ⟨qt,D.cross p pt q qt (lp.trans lq.symm) ne⟩
  have h := Finset.card_le_card sub
  have g := Finset.card_erase_add_one pg
  change _≤degree T (D.mate p) at h
  omega

theorem groupIn {s p} (pg : p∈D.group s) : (D.group s).card≤degree M p+1 := by
  classical
  obtain ⟨pt,lp⟩ := Finset.mem_filter.mp pg
  let F := (D.group s).erase p
  have sub : F⊆T := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have into : F.image D.mate⊆M.filter (fun y => y∈near p) := by
    intro m ym
    obtain ⟨q,qf,rfl⟩ := Finset.mem_image.mp ym
    obtain ⟨ne,g⟩ := Finset.mem_erase.mp qf
    obtain ⟨qt,lq⟩ := Finset.mem_filter.mp g
    exact Finset.mem_filter.mpr ⟨D.mates _ qt,near_mem.mpr (near_mem.mp (D.cross q qt p pt (lq.trans lp.symm) ne.symm)).symm⟩
  have h := Finset.card_le_card into
  rw [Finset.card_image_of_injOn (D.unique.mono sub)] at h
  change ((D.group s).erase p).card ≤ degree M p at h
  have g := Finset.card_erase_add_one pg
  omega

theorem degreeMono {A B : Finset V} (sub : A⊆B) (y : V) : degree A y≤degree B y :=
  Finset.card_le_card (Finset.filter_subset_filter _ sub)

theorem groupCapTwo {A B : Finset V} (ta : T⊆A) (mb : M⊆B)
    (thin : (B.filter (fun y => 2≤degree A y)).card≤2 ∨ (A.filter (fun x => 2≤degree B x)).card≤2)
    (s) : (D.group s).card≤2 := by
  classical
  by_contra! three
  have sub : D.group s⊆T := Finset.filter_subset _ _
  rcases thin with low|low
  · have image : (D.group s).image D.mate⊆B.filter (fun y => 2≤degree A y) := by
      intro y ym
      obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp ym
      have h := D.groupOut pm
      have a := degreeMono ta (D.mate p)
      exact Finset.mem_filter.mpr ⟨mb (D.mates p (sub pm)),by omega⟩
    have h := (Finset.card_le_card image).trans low
    rw [Finset.card_image_of_injOn (D.unique.mono sub)] at h
    omega
  · have sub' : D.group s⊆A.filter (fun x => 2≤degree B x) := by
      intro p pm
      have h := D.groupIn pm
      have b := degreeMono mb p
      exact Finset.mem_filter.mpr ⟨ta (sub pm),by omega⟩
    exact (Nat.not_le_of_lt three) ((Finset.card_le_card sub').trans low)

include D in
theorem thinBound {A B : Finset V} (ta : T⊆A) (mb : M⊆B)
    (thin : (B.filter (fun y => 2≤degree A y)).card≤2 ∨ (A.filter (fun x => 2≤degree B x)).card≤2) :
    T.card≤2*J.card := by
  have h := Finset.sum_le_sum (s:=J) (fun s _ => D.groupCapTwo ta mb thin s)
  simpa only [groupSum,Finset.sum_const,smul_eq_mul,Nat.mul_comm J.card] using h
end Packing
end Cached8101.Cross
#print axioms Cached8101.Cross.actualPacking
#print axioms Cached8101.Cross.Packing.thinBound
