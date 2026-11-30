import PEqualNP.Research.L_meta_8101.L_meta_8101_P7TaggedCross
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7DegreeWindow
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices
set_option maxHeartbeats 600000
/-- For a tagged vertex with a unique pure label, every nonempty spare
deletion set has a real supporting line on the opposite shore. -/
theorem spareTrace (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (fr : SmallFrame K f c) {p s} (pc : color p=(!c))
    (sp : s∈positions K.A K.B p) (nf : s≠f p) (nj : s≠fr.j)
    (nz : (omissions K (!c) s).Nonempty) :
    ∃y,color y=c ∧ omissions K (!c) s⊆near y ∩ core K.A K.B (!c) := by
  rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) nf) with free|own
  · have np : s∉pureSigns K f (!c) := fun h => nj (Finset.mem_singleton.mp (fr.unique ▸ h))
    obtain ⟨y,yc,sub⟩ := oneOmitPencil K (Finset.mem_sdiff.mp free).1 np nz
    have col : color y=(!(!c)) := mem_sameColor.mp (Finset.mem_inter.mp yc).2
    exact ⟨y,by simpa only [Bool.not_not] using col,fun _ h => Finset.mem_inter.mpr ⟨sub h,(Finset.mem_filter.mp h).1⟩⟩
  · obtain ⟨y,ym,ys⟩ := Finset.mem_image.mp own
    have yc := (coreMem.mp (Finset.mem_sdiff.mp ym).1).1
    exact ⟨y,by simpa only [Bool.not_not] using yc,fun _ h => Finset.mem_inter.mpr ⟨omissionPencil yc (ys ▸ (ho y).1) h,(Finset.mem_filter.mp h).1⟩⟩

def fourLines (A : Finset V) (c : Bool) := (sameColor c).filter fun y => degree A y=4
def fourPoints (A : Finset V) (c : Bool) := (fourLines A c).biUnion fun y => near y ∩ A

/-- At the extremal (10,9) profile, each tagged point paired to a one-line
forces the union of the two four-lines to be exactly the eight other
points outside its partner's line. -/
theorem missesFour (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (fr : SmallFrame K f c) {p m} (pt : p∈tagged f (!c)) (mc : color m=c) (same : f m=f p)
    (ten : (core K.A K.B (!c)).card=10) (one : degree (core K.A K.B (!c)) m=1)
    (cap : ∀y,color y=c → degree (core K.A K.B (!c)) y≤4)
    (size : (fourPoints (core K.A K.B (!c)) c).card≤8) :
    8≤(fourPoints (core K.A K.B (!c)) c).card ∧ p∉fourPoints (core K.A K.B (!c)) c := by
  classical
  let A := core K.A K.B (!c)
  let M := near m ∩ A
  let O := omissions K (!c)
  let T := ((positions K.A K.B p).erase (f p)).erase fr.j
  let H := fourPoints A c
  have pd := taggedInCore ho pref (!c) pt
  have pc := (coreMem.mp pd).1
  have sj := memUnused.mp (Finset.mem_sdiff.mp fr.dest).1 p
  have two : T.card≤2 := twoSpares K (mem_positions.mpr (ho p).1) (mem_positions.mpr (fr.big pd)) sj
  have route (s) (st : s∈T) (nz : (O s).Nonempty) :
      ∃y,color y=c ∧ O s⊆near y ∩ A := by
    obtain ⟨nj,sh⟩ := Finset.mem_erase.mp st
    obtain ⟨nf,sp⟩ := Finset.mem_erase.mp sh
    exact spareTrace K ho pref fr pc sp nf nj nz
  have upper (s) (st : s∈T) : (O s).card≤4 := by
    by_cases nz : (O s).Nonempty
    · obtain ⟨y,yc,sub⟩ := route s st nz
      exact (Finset.card_le_card sub).trans ((intersections _ _).le.trans (cap y yc))
    · rw [Finset.not_nonempty_iff_eq_empty.mp nz]; decide
  have big : A.erase p⊆M ∪ T.biUnion O := by
    intro q qm
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qm
    obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
    have nj : s≠fr.j := fun eq => omissionAbsent om (eq ▸ fr.big qd)
    by_cases eq : s=f p
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨omissionPencil (by simpa only [Bool.not_not] using mc) (eq ▸ same ▸ (ho m).1) om,qd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨nj,Finset.mem_erase.mpr ⟨eq,sp⟩⟩,om⟩)
  have szM : M.card=1 := (intersections _ _).trans one
  have szA : (A.erase p).card=9 := by have z := Finset.card_erase_add_one (show p∈A from pd); change A.card=10 at ten; omega
  have min := (Finset.card_le_card big).trans (Finset.card_union_le _ _)
  have totals : (T.biUnion O).card≤∑s∈T,(O s).card := Finset.card_biUnion_le
  have all (s) (st : s∈T) : (O s).card=4 := by
    have other := Finset.sum_le_sum (s:=T.erase s) (fun t tm => upper t (Finset.mem_erase.mp tm).2)
    simp only [Finset.sum_const,smul_eq_mul] at other
    have e := Finset.sum_erase_add T (fun i => (O i).card) st
    have z := Finset.card_erase_add_one st
    have up := upper s st
    omega
  have forced : (A.erase p) \ M⊆H := by
    intro q qm
    obtain ⟨qa,out⟩ := Finset.mem_sdiff.mp qm
    rcases Finset.mem_union.mp (big qa) with inM|other
    · exact (out inM).elim
    obtain ⟨s,st,qs⟩ := Finset.mem_biUnion.mp other
    obtain ⟨y,yc,sub⟩ := route s st ⟨q,qs⟩
    have lo := (Finset.card_le_card sub).trans (intersections _ _).le
    have up := cap y yc
    have ys : y∈fourLines A c := Finset.mem_filter.mpr ⟨mem_sameColor.mpr yc,by have z := all s st; change degree A y≤4 at up; omega⟩
    exact Finset.mem_biUnion.mpr ⟨y,ys,sub qs⟩
  have diff := Finset.card_sdiff_add_card_inter (A.erase p) M
  have inter := Finset.card_le_card (Finset.inter_subset_right : A.erase p ∩ M⊆M)
  have included := Finset.card_le_card forced
  change H.card≤8 at size
  have exactSet : (A.erase p) \ M=H := Finset.eq_of_subset_of_card_le forced (by omega)
  refine ⟨by change 8≤H.card; omega,?_⟩
  change p∉H
  rw [←exactSet]
  exact fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
end Cached8101.Cross
#print axioms Cached8101.Cross.missesFour

