import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PeakAvoidance
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7FivePencils
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices
set_option maxHeartbeats 600000
/-- After a four-point pencil has consumed the first spare, a point with
a one-neighbor mate must avoid a three-point pencil in the residual five. -/
theorem residualThree (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (fr : SmallFrame K f c) {p m u} (pt : p∈tagged f (!c)) (mc : color m=c) (same : f m=f p)
    (a : (core K.A K.B (!c)).card=9) (one : degree (core K.A K.B (!c)) m≤1)
    (cap : ∀y,color y=c → degree (core K.A K.B (!c)) y≤4)
    (unique : ∀y,color y=c → degree (core K.A K.B (!c)) y=4 → y=u)
    (u4 : degree (core K.A K.B (!c)) u=4) (miss : p∉near u) :
    ∃y, degree (core K.A K.B (!c) \ (near u ∩ core K.A K.B (!c))) y=3 ∧ p∉near y := by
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
  have szA := Finset.card_erase_add_one (show p∈A from pd)
  have szM : M.card≤1 := (intersections _ _).le.trans one
  have need := (Finset.card_le_card big).trans (Finset.card_union_le _ _)
  change A.card=9 at a
  have some : ∃s∈T,4≤(O s).card := by
    by_contra! none
    have bound := (Finset.card_biUnion_le_card_mul T O 3 (fun s st => by have := none s st; omega)).trans (Nat.mul_le_mul_right 3 two)
    omega
  obtain ⟨s,st,large⟩ := some
  obtain ⟨y,yc,sub⟩ := route s st (Finset.card_pos.mp (by omega))
  have low := (Finset.card_le_card sub).trans (intersections _ _).le
  have lim := cap y yc
  change degree A y≤4 at lim
  have yu := unique y yc (by change degree A y=4; omega)
  subst y
  let S := A \ (near u ∩ A)
  have s5 : S.card=5 := by
    dsimp only [S]; rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,intersections,a,u4]
  have ps : p∈S := Finset.mem_sdiff.mpr ⟨pd,fun h => miss (Finset.mem_inter.mp h).1⟩
  have small := Finset.card_erase_add_one ps
  let V' := T.erase s
  let Q (i) := O i ∩ S
  have vSize := Finset.card_erase_add_one st
  have residual : S.erase p⊆M ∪ V'.biUnion Q := by
    intro x xm
    obtain ⟨xp,xs⟩ := Finset.mem_erase.mp xm
    obtain ⟨xa,xu⟩ := Finset.mem_sdiff.mp xs
    rcases Finset.mem_union.mp (big (Finset.mem_erase.mpr ⟨xp,xa⟩)) with h|h
    · exact Finset.mem_union_left _ h
    obtain ⟨j,jt,xj⟩ := Finset.mem_biUnion.mp h
    have diff : j≠s := fun eq => xu (sub (eq ▸ xj))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨diff,jt⟩,Finset.mem_inter.mpr ⟨xj,xs⟩⟩)
  have need' := (Finset.card_le_card residual).trans (Finset.card_union_le _ _)
  have some' : ∃j∈V',3≤(Q j).card := by
    by_contra! none
    have bound := Finset.card_biUnion_le_card_mul V' Q 2 (fun i it => by have := none i it; omega)
    change V'.card+1=T.card at vSize
    omega
  obtain ⟨j,jv,large'⟩ := some'
  have jt : j∈T := (Finset.mem_erase.mp jv).2
  obtain ⟨v,vc,rout⟩ := route j jt (by
    obtain ⟨x,xm⟩ := Finset.card_pos.mp (show 0<(Q j).card by omega)
    exact ⟨x,(Finset.mem_inter.mp xm).1⟩)
  have inn : Q j⊆near v ∩ S := fun x xm => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (rout (Finset.mem_inter.mp xm).1)).1,(Finset.mem_inter.mp xm).2⟩
  have diff : v≠u := by
    intro eq
    obtain ⟨x,xm⟩ := Finset.card_pos.mp (show 0<(Q j).card by omega)
    have source := rout (Finset.mem_inter.mp xm).1
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp xm).2).2 (eq ▸ source)
  have capv := cap v vc
  have neq : degree A v≠4 := fun eq => diff (unique v vc eq)
  have count := (Finset.card_le_card inn).trans (intersections _ _).le
  have lift : near v ∩ S⊆near v ∩ A := fun x xm =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp xm).1,(Finset.mem_sdiff.mp (Finset.mem_inter.mp xm).2).1⟩
  have upper := Finset.card_le_card lift
  rw [intersections,intersections] at upper
  change degree A v≤4 at capv
  have exactRange : Q j=near v ∩ S := Finset.eq_of_subset_of_card_le inn (by rw [intersections]; omega)
  refine ⟨v,by change degree S v=3; omega,fun h => ?_⟩
  have jh : p∈Q j := exactRange ▸ Finset.mem_inter.mpr ⟨h,ps⟩
  have pos := (Finset.mem_erase.mp (Finset.mem_erase.mp jt).2).2
  exact omissionAbsent (Finset.mem_inter.mp jh).1 (mem_positions.mp pos)
end Cached8101.Cross
#print axioms Cached8101.Cross.residualThree
