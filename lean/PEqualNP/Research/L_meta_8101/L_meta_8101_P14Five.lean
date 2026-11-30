import PEqualNP.Research.L_meta_8101.L_meta_8101_P14MixedCaps
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14AnchorMarket7Z8X2Y3W2N1M1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14AnchorMarket7Z9X2Y2W2N1M1
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near pureSigns vertices
set_option maxHeartbeats 1500000
def fiveLeft:List Caps:=[⟨6,3,3,3⟩,⟨6,3,4,2⟩,⟨6,4,3,2⟩,⟨7,3,3,2⟩,⟨8,2,2,3⟩]
theorem sevenFive {K f S c D} (C:State K f S c 7 10 10 2 2 1 D)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) : D∈fiveLeft:=by
  obtain ⟨mem,l,r⟩:=sevenState C e
  have rev:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using e
  have sl {d F} (V:State K f S d 7 10 10 2 2 1 F) (ed:edges (core K.A K.B d) (core K.A K.B (!d))=15)
      (pos:0<F.w) (small:F.x+F.w≤4):(∑i∈mixed K f d,ProfileRoute.h K f d i)≤1:=by
    have other:=sevenAnchorCaps V.flip (by simpa only [Bool.not_not,symmetric (core K.A K.B (!d)) (core K.A K.B d)] using ed) pos
    have cap:=other.2 small
    simp only [Bool.not_not] at cap
    obtain ⟨s,eq⟩:=Finset.card_eq_one.mp V.mixedSize
    have h:=cap s (eq ▸ Finset.mem_singleton_self _)
    rwa [eq,Finset.sum_singleton]
  have cn {d F} (V:State K f S d 7 10 10 2 2 1 F):(activeMix K f d).card≤1:=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans V.mixedSize.le
  have a {d} (V:State K f S d 7 10 10 2 2 1 AnchorMarket7Z8X2Y3W2.D)
      (ed:edges (core K.A K.B d) (core K.A K.B (!d))=15) (lim:Allowed K f d 1):False:=
    smallHolderMarket V ed Deposit7A9.checked (Deposit7A9.mono (8:Fin 16) (5:Fin 10)) (by decide) lim (cn V) le_rfl
      (sl V ed (by decide) (by decide)) AnchorMarket7Z8X2Y3W2.coverage AnchorMarket7Z8X2Y3W2N1M1.dominates AnchorMarket7Z8X2Y3W2N1M1.pairs
  have b {d} (V:State K f S d 7 10 10 2 2 1 AnchorMarket7Z9X2Y2W2.D)
      (ed:edges (core K.A K.B d) (core K.A K.B (!d))=15) (lim:Allowed K f d 1):False:=
    smallHolderMarket V ed Deposit7A9.checked (Deposit7A9.mono (9:Fin 16) (4:Fin 10)) (by decide) lim (cn V) le_rfl
      (sl V ed (by decide) (by decide)) AnchorMarket7Z9X2Y2W2.coverage AnchorMarket7Z9X2Y2W2N1M1.dominates AnchorMarket7Z9X2Y2W2N1M1.pairs
  have cuts:D∈fiveLeft ∨ D=AnchorMarket7Z8X2Y3W2.D ∨ D.flip=AnchorMarket7Z8X2Y3W2.D ∨ D=AnchorMarket7Z9X2Y2W2.D ∨ D=⟨10,2,2,1⟩:=
    of_decide_eq_true (List.all_eq_true.mp (show sevenLeft.all (fun d=>decide (d∈fiveLeft ∨ d=AnchorMarket7Z8X2Y3W2.D ∨ d.flip=AnchorMarket7Z8X2Y3W2.D ∨ d=AnchorMarket7Z9X2Y2W2.D ∨ d=⟨10,2,2,1⟩))=true by decide) D mem)
  rcases cuts with ok|ha|hb|hc|hd
  · exact ok
  · exact (a (ha ▸ C) e l).elim
  · exact (a (hb ▸ C.flip) rev r).elim
  · exact (b (hc ▸ C) e l).elim
  · subst D;have h:4≤2+1:=(sevenAnchorCaps C e (by decide)).1;omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sevenFive
