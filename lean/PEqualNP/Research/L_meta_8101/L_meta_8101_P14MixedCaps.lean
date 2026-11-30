import PEqualNP.Research.L_meta_8101.L_meta_8101_P14AnchorPencil
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenSquare
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near pureSigns vertices
set_option maxHeartbeats 1000000

theorem liveSeven {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    0<(activeMix K f c).card:=by
  have t:=square15Coarse K C.owns C.prefers C.tight c C.leftSize C.rightSize e (by rw [C.pure,C.otherPure])
  rw [C.shared,C.pure,C.otherPure,C.allocation] at t
  by_contra! none;exact sevenInactive C e t none

theorem sevenAnchorCaps {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (w:0<D.w):
    4≤D.y+D.w ∧ (D.y+D.w≤4 → ∀i∈mixed K f (!c),ProfileRoute.h K f (!c) i≤1):=by
  classical
  let A:=core K.A K.B c;let B:=core K.A K.B (!c);let W:=clearOf A (fringe K f (!c))
  let T:=tagged f (!c)
  obtain ⟨i,alone⟩:=Finset.card_eq_one.mp C.mixedSize
  have opp:mixed K f (!c)={i}:=(mixed_swap K f c).trans alone
  let Z:=T∩vertices K.A K.B i
  have zz:Z.Nonempty:=by
    have rev:=liveSeven C.flip (by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e)
    obtain ⟨j,jm⟩:=Finset.card_pos.mp rev
    obtain ⟨mix,hm⟩:=Finset.mem_filter.mp jm
    obtain rfl:=Finset.mem_singleton.mp (opp ▸ mix)
    exact Finset.card_pos.mp hm
  have into:Z⊆B:=Finset.inter_subset_left.trans (taggedInCore C.owns C.prefers (!c))
  have each (y) (ym:y∈Z):7≤D.y+D.w+degree A y:=by
    obtain ⟨yt,hit⟩:=Finset.mem_inter.mp ym
    have step:=anchorPencil C.owns C.prefers C.shared C.leftSize C.rightSize e C.pure (C.allocation ▸ w)
      alone (mem_sameColor.mp (Finset.mem_filter.mp yt).1) hit
    rw [C.allocation] at step
    have inc:=Packing.degreeMono (Finset.sdiff_subset:W⊆A) y
    change degree W y≤degree A y at inc
    change 7≤D.y+D.w+degree W y at step
    omega
  obtain ⟨y,ym⟩:=zz
  have lim:=each y ym
  have cap:degree A y≤3:=(square15Degrees K c C.leftSize C.rightSize e).1 y (into ym)
  refine ⟨by omega,?_⟩
  intro low j jm;obtain rfl:=Finset.mem_singleton.mp (opp ▸ jm)
  change Z.card≤1
  apply Finset.card_le_one.mpr
  intro u um v vm
  have ud:=each u um;have vd:=each v vm
  apply richUnique (c:=!c) (A:=B) (B:=A)
    (fun _ h=>mem_sameColor.mpr (coreMem.mp h).1)
    (by simpa only [Bool.not_not] using (show A⊆sameColor c from fun _ h=>mem_sameColor.mpr (coreMem.mp h).1))
    C.rightSize C.leftSize ((symmetric B A).trans e) (into um) (into vm) (by omega) (by omega)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sevenAnchorCaps
