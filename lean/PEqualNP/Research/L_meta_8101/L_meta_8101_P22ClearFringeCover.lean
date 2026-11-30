import PEqualNP.Research.L_meta_8101.L_meta_8101_P22LowPureCover
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
attribute [local irreducible] core near pureSigns vertices
set_option maxHeartbeats 1100000

/-- Every clear fringe vertex with at most d tagged neighbors needs a pure
sign whose primary and backup groups both have size at most d. -/
theorem lowClearFringe {K f c} (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (d:Nat):
    ((clearOf (fringe K f c) (fringe K f (!c))).filter (fun q=>degree (tagged f (!c)) q≤d)).card≤
      ∑s∈pureSigns K f c,if max (R.n s) (F.t s)≤d then FreeRoute.b K f c s else 0:=by
  classical
  let T:=clearOf (fringe K f c) (fringe K f (!c))
  have inc:T⊆fringe K f c:=Finset.sdiff_subset
  have cap:=lowPureCover R F ho T true d 0 (inc.trans Finset.sdiff_subset)
    (fun q qm=>by rw [if_neg (Finset.mem_sdiff.mp (inc qm)).2]) (fun _ q qm=>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (inc qm)).1,(Finset.mem_sdiff.mp qm).2⟩)
  have eq (s:OperandId 20):T∩vertices K.A K.B s=FreeRoute.B K f c s:=by
    ext q;simp only [T,FreeRoute.B,clearOf,fringeHeld,Finset.mem_inter,Finset.mem_sdiff];tauto
  simpa only [ite_true,Nat.add_zero,eq] using cap
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.lowClearFringe
