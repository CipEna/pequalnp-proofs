import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossEquality
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SecondaryDemand
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near
theorem intersections (A : Finset V) (m : V) : (near m ∩ A).card=degree A m := by
  unfold degree
  congr 1
  ext x
  simp only [Finset.mem_inter,Finset.mem_filter]
  exact and_comm
/-- Each tagged vertex sees all other core vertices deleted by its own sign and
at most two spares. Each spare that deletes a point can be traced to a real pencil. -/
theorem taggedLoad (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (fr : SmallFrame K f c) {p m} (pt : p∈tagged f (!c)) (mc : color m=c)
    (same : f m=f p) {d : Nat}
    (degreeBound : ∀y, color y=c → degree (core K.A K.B (!c)) y≤d) :
    (core K.A K.B (!c)).card≤1+degree (core K.A K.B (!c)) m+2*d := by
  classical
  let D := core K.A K.B (!c)
  let O := omissions K (!c)
  let T := ((positions K.A K.B p).erase (f p)).erase fr.j
  have pd := taggedInCore ho pref (!c) pt
  have pc := (coreMem.mp pd).1
  have sj := memUnused.mp (Finset.mem_sdiff.mp fr.dest).1 p
  have lim : T.card≤2 := twoSpares K (mem_positions.mpr (ho p).1) (mem_positions.mpr (fr.big pd)) sj
  have cap (s) (st : s∈T) : (O s).card≤d := by
    obtain ⟨nj,sh⟩ := Finset.mem_erase.mp st
    obtain ⟨nf,sp⟩ := Finset.mem_erase.mp sh
    by_cases pO : (O s).Nonempty
    · have pencil : ∃y,color y=c ∧ O s⊆near y := by
        rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) nf) with free|own
        · have np : s∉pureSigns K f (!c) := fun h => nj (Finset.mem_singleton.mp (fr.unique ▸ h))
          obtain ⟨y,yc,ys⟩ := oneOmitPencil K (Finset.mem_sdiff.mp free).1 np pO
          have col : color y=(!(!c)) := mem_sameColor.mp (Finset.mem_inter.mp yc).2
          exact ⟨y,by simpa only [Bool.not_not] using col,ys⟩
        · obtain ⟨y,ym,ys⟩ := Finset.mem_image.mp own
          have yc := (coreMem.mp (Finset.mem_sdiff.mp ym).1).1
          exact ⟨y,by simpa only [Bool.not_not] using yc,fun _ h => omissionPencil yc (ys ▸ (ho y).1) h⟩
      obtain ⟨y,yc,sub⟩ := pencil
      have subset : O s⊆near y ∩ D := fun q qm => Finset.mem_inter.mpr ⟨sub qm,(Finset.mem_filter.mp qm).1⟩
      exact (Finset.card_le_card subset).trans ((intersections D y).le.trans (degreeBound _ yc))
    · rw [Finset.not_nonempty_iff_eq_empty.mp pO]; exact Nat.zero_le _
  have incl : D.erase p⊆(near m ∩ D) ∪ T.biUnion O := by
    intro q qm
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qm
    obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
    have ne : s≠fr.j := fun eq => omissionAbsent om (eq ▸ fr.big qd)
    by_cases sameS : s=f p
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨omissionPencil (by simpa only [Bool.not_not] using mc) (sameS ▸ same ▸ (ho m).1) om,qd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨ne,Finset.mem_erase.mpr ⟨sameS,sp⟩⟩,om⟩)
  have bound := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have spare := (Finset.card_biUnion_le_card_mul T O d cap).trans (Nat.mul_le_mul_right d lim)
  have sz := Finset.card_erase_add_one (show p∈D from pd)
  rw [intersections] at bound
  change D.card≤1+degree D m+2*d
  omega

theorem uniqueNineStrict (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (one : (pureSigns K f (!c)).card=1)
    (a : (core K.A K.B (!c)).card=9) (b : (core K.A K.B c).card=9) :
    10≤edges (core K.A K.B (!c)) (core K.A K.B c) := by
  classical
  let A := core K.A K.B (!c)
  let B := core K.A K.B c
  have ap : A⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!(!c)) := fun _ h => mem_sameColor.mpr (by simpa only [Bool.not_not] using (coreMem.mp h).1)
  have lower := (fourBounds ap bp).2.1 a b
  change 10≤edges A B
  by_contra! low
  have eq : edges A B=9 := by omega
  obtain ⟨inside,outside⟩ := equalityDegrees ap bp a b eq
  obtain ⟨fr⟩ := NineAxes.frameOfPure K ho one
  have six := allAtLeastSix K ho pref
  have size := taggedCount ho (!c)
  obtain ⟨p,pt⟩ := Finset.card_pos.mp (show 0<(tagged f (!c)).card by omega)
  obtain ⟨m,mc,same,_⟩ := tagPartner ho pt
  have mc' : color m=c := by simpa only [Bool.not_not] using mc
  have mt : m∈tagged f c := Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc',same ▸ (Finset.mem_filter.mp pt).2⟩
  have dm := inside m (taggedInCore ho pref c mt)
  have cap (y) (yc : color y=c) : degree A y≤3 := by
    by_cases yb : y∈B
    · exact (inside y yb).le.trans (by decide)
    · exact (outside y (Finset.mem_sdiff.mpr ⟨mem_sameColor.mpr (by simpa only [Bool.not_not] using yc),yb⟩)).le
  have imp := taggedLoad K ho pref fr pt mc' same cap
  change A.card≤1+degree A m+2*3 at imp
  change A.card=9 at a
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.taggedLoad
#print axioms Cached8101.Cross.uniqueNineStrict
