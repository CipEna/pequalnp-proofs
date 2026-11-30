import PEqualNP.Research.L_meta_8101.L_meta_8101_P21MixedBudget
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (v)
attribute [local irreducible] core pureSigns
noncomputable def service {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (s:OperandId 20):Nat:=
  Fringe18.fringePay (F.t s) (FreeRoute.g K f c s) (v K f c s)
noncomputable def pureService {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R):Nat:=
  ∑s∈pureSigns K f c,service F s
theorem forcedFringe {K f c m} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (o:∀z,Owns K.A K.B z (f z)) (p:PrefersSingles K.A K.B f) (one:mixed K f c={m})
    (deficit:pureService F<(fringe K f c).card):0<v K f c m:=by
  have need:(fringe K f c).card≤∑s∈freeFor K f c,service F s:=Fringe18.fringeDemand F o p
  rw [freeParts,one,Finset.sum_singleton] at need
  change (fringe K f c).card≤pureService F+service F m at need
  by_contra! h
  have zero:v K f c m=0:=by omega
  have dead:service F m=0:=by simp [service,Fringe18.fringePay,zero]
  omega
/-- A sole mixed sign that both shores require for their own fringe service
cannot serve opposite holders on either side. Both demands must be met by pure signs. -/
theorem twoDeficits {K f c m} {R:ProfileRoute K f c} {Q:ProfileRoute K f (!c)}
    (F:FreeRoute K f c R) (G:FreeRoute K f (!c) Q)
    (ho:∀z,Owns K.A K.B z (f z)) (pref:PrefersSingles K.A K.B f) (α β r d:Nat)
    (row:∀z∈core K.A K.B c,degree (core K.A K.B (!c)) z≤r)
    (col:∀z∈core K.A K.B (!c),degree (core K.A K.B c) z≤d)
    (one:mixed K f c={m}) (l:pureService F<(fringe K f c).card) (h:pureService G<(fringe K f (!c)).card):
    α*holders K f c+β*holders K f (!c)≤
      (∑s∈pureSigns K f c,relaxed F r α s)+(∑s∈pureSigns K f (!c),relaxed G d β s):=by
  have fl:=forcedFringe F ho pref one l
  have fr:=forcedFringe G ho pref ((mixed_swap K f c).trans one) h
  simpa only [one,Finset.sum_singleton,if_pos (And.intro fl fr),Nat.add_zero] using
    weightedSameSign F G ho pref α β r d row col
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.twoDeficits
