import PEqualNP.Research.L_meta_8101.L_meta_8101_P7ExtremalSpare
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices
set_option maxHeartbeats 600000
/-- A tagged point on a one-pure shore must avoid a maximum-degree line
whenever its mate plus two smaller pencils do not cover all other points. -/
theorem peakAvoidance (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (fr : SmallFrame K f c) {p m} (pt : p∈tagged f (!c)) (mc : color m=c) (same : f m=f p)
    (d : Nat) (cap : ∀y,color y=c → degree (core K.A K.B (!c)) y≤d+1)
    (short : 1+degree (core K.A K.B (!c)) m+2*d<(core K.A K.B (!c)).card) :
    ∃y,color y=c ∧ degree (core K.A K.B (!c)) y=d+1 ∧ p∉near y := by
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
  have big : A.erase p⊆M ∪ T.biUnion O := by
    intro q qm
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qm
    obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
    have nj : s≠fr.j := fun eq => omissionAbsent om (eq ▸ fr.big qd)
    by_cases eq : s=f p
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨omissionPencil (by simpa only [Bool.not_not] using mc) (eq ▸ same ▸ (ho m).1) om,qd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨nj,Finset.mem_erase.mpr ⟨eq,sp⟩⟩,om⟩)
  by_contra! fail
  have upper (s) (st : s∈T) : (O s).card≤d := by
    by_contra! large
    obtain ⟨y,yc,sub⟩ := route s st (Finset.card_pos.mp (by omega))
    have sz := (Finset.card_le_card sub).trans (intersections _ _).le
    have bound := cap y yc
    change degree A y≤d+1 at bound
    have sameSet : O s=near y ∩ A := Finset.eq_of_subset_of_card_le sub (by rw [intersections]; omega)
    have ydeg : degree A y=d+1 := by omega
    have hit := fail y yc ydeg
    have om : p∈O s := sameSet ▸ Finset.mem_inter.mpr ⟨hit,pd⟩
    have sh := (Finset.mem_erase.mp (Finset.mem_erase.mp st).2).2
    exact omissionAbsent om (mem_positions.mp sh)
  have sum := (Finset.card_le_card big).trans (Finset.card_union_le _ _)
  have u := (Finset.card_biUnion_le_card_mul T O d upper).trans (Nat.mul_le_mul_right d two)
  have erase := Finset.card_erase_add_one (show p∈A from pd)
  have mt : M.card=degree A m := intersections _ _
  change 1+degree A m+2*d<A.card at short
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.peakAvoidance
