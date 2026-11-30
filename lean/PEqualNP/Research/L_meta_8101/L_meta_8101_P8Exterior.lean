import PEqualNP.Research.L_meta_8101.L_meta_8101_P8AllCore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7ExtremalSpare
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 750000
noncomputable def liveLabels (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  (freeFor K f c).filter fun j => ¬Disjoint (vertices K.A K.B j) (core K.A K.B c)

/-- Two distinct spare labels are consumed by a single tagged row when
its own pencil and any one large and one internal pencil cannot cover
the remaining core. Neither spare can hold an opposite core vertex. -/
theorem twoExteriorSpares (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (fr : SmallFrame K f c) {p m} (pt : p∈tagged f (!c)) (mc : color m=c) (same : f m=f p)
    {g d : Nat} (cap : ∀y,color y=c → degree (core K.A K.B (!c)) y≤g)
    (inside : ∀y∈core K.A K.B c,degree (core K.A K.B (!c)) y≤d)
    (short : 1+degree (core K.A K.B (!c)) m+g+d<(core K.A K.B (!c)).card) :
    (liveLabels K f c).card+2≤(freeFor K f c).card := by
  classical
  let A := core K.A K.B (!c)
  let M := near m ∩ A
  let O := omissions K (!c)
  let T := ((positions K.A K.B p).erase (f p)).erase fr.j
  have pd := taggedInCore ho pref (!c) pt
  have pc := (coreMem.mp pd).1
  have sj := memUnused.mp (Finset.mem_sdiff.mp fr.dest).1 p
  have two : T.card≤2 := twoSpares K (mem_positions.mpr (ho p).1) (mem_positions.mpr (fr.big pd)) sj
  have route (s) (st : s∈T) (nz : (O s).Nonempty) :
      ∃y,color y=c ∧ O s⊆near y ∩ A := by
    obtain ⟨nj,sh⟩ := Finset.mem_erase.mp st
    obtain ⟨nf,sp⟩ := Finset.mem_erase.mp sh
    exact spareTrace K ho pref fr pc sp nf nj nz
  have upper (s) (st : s∈T) : (O s).card≤g := by
    by_cases nz : (O s).Nonempty
    · obtain ⟨y,yc,sub⟩ := route s st nz
      exact (Finset.card_le_card sub).trans ((intersections _ _).le.trans (cap y yc))
    · rw [Finset.not_nonempty_iff_eq_empty.mp nz,Finset.card_empty]; exact Nat.zero_le _
  have big : A.erase p⊆M ∪ T.biUnion O := by
    intro q qm
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qm
    obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
    have nj : s≠fr.j := fun eq => omissionAbsent om (eq ▸ fr.big qd)
    by_cases eq : s=f p
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨omissionPencil (by simpa only [Bool.not_not] using mc) (eq ▸ same ▸ (ho m).1) om,qd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨nj,Finset.mem_erase.mpr ⟨eq,sp⟩⟩,om⟩)
  have size:=Finset.card_erase_add_one (show p∈A from pd)
  have min:=(Finset.card_le_card big).trans (Finset.card_union_le _ _)
  have union : (T.biUnion O).card≤∑s∈T,(O s).card := Finset.card_biUnion_le
  have dm : M.card=degree A m:=intersections _ _
  change 1+degree A m+g+d<A.card at short
  have allSum:=Finset.sum_le_sum (s:=T) upper
  rw [Finset.sum_const,smul_eq_mul] at allSum
  have pair : T.card=2 := by
    by_contra ne
    have v : T.card≤1:=by omega
    have x:=Nat.mul_le_mul_right g v
    rw [Nat.one_mul] at x
    omega
  have high (s) (st : s∈T) : d<(O s).card := by
    have rest:=Finset.sum_le_sum (s:=T.erase s) (fun t tm => upper t (Finset.mem_erase.mp tm).2)
    rw [Finset.sum_const,smul_eq_mul] at rest
    have rem : (T.erase s).card=1:=by have h:=Finset.card_erase_add_one st; omega
    rw [rem,Nat.one_mul] at rest
    have split:=Finset.sum_erase_add T (fun i => (O i).card) st
    omega
  have sub : T⊆freeFor K f c \ liveLabels K f c := by
    intro s st
    obtain ⟨nj,fs⟩:=Finset.mem_erase.mp st
    obtain ⟨nf,sp⟩:=Finset.mem_erase.mp fs
    have dis : Disjoint (vertices K.A K.B s) (core K.A K.B c) := by
      apply Finset.disjoint_left.mpr
      intro y ys yc
      have col:=(coreMem.mp yc).1
      have lim : O s⊆near y ∩ A:=fun _ om => Finset.mem_inter.mpr ⟨omissionPencil (by simpa only [Bool.not_not] using col) ys om,(Finset.mem_filter.mp om).1⟩
      have h:=(Finset.card_le_card lim).trans ((intersections _ _).le.trans (inside _ yc))
      exact (Nat.not_lt_of_ge h) (high s st)
    have frs : s∈freeFor K f (!c) := by
      rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) nf) with frs|own
      · exact frs
      · obtain ⟨y,ym,ys⟩:=Finset.mem_image.mp own
        exact (Finset.disjoint_left.mp dis (ys ▸ (ho y).1) (by simpa only [Bool.not_not] using (Finset.mem_sdiff.mp ym).1)).elim
    have np : s∉pureSigns K f (!c):=fun h => nj (Finset.mem_singleton.mp (fr.unique ▸ h))
    have mixedS : s∈mixed K f (!c):=Finset.mem_sdiff.mpr ⟨frs,np⟩
    rw [mixed_swap K f c] at mixedS
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp mixedS).1,fun live => (Finset.mem_filter.mp live).2 dis⟩
  have lim:=Finset.card_le_card sub
  have rem:=Finset.card_sdiff_add_card_eq_card (show liveLabels K f c⊆freeFor K f c from Finset.filter_subset _ _)
  omega

end Cached8101.Cross
#print axioms Cached8101.Cross.twoExteriorSpares
