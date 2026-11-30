import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Close9K6P2Q2
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 800000
theorem noWindow9 (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool)
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (sort : (pureSigns K f c).card≤(pureSigns K f (!c)).card)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) : False := by
  let k:=(paired f).card; let p:=(pureSigns K f c).card; let q:=(pureSigns K f (!c)).card
  let m:=(mixed K f c).card; let D:=actual K f c
  have lo : 6≤k:=allAtLeastSix K ho pref
  have upper : k≤9:=(taggedCount ho c).symm.le.trans ((Finset.card_le_card (taggedInCore ho pref c)).trans a.le)
  by_cases nine : k=9
  · have bound:=nineSharedFloor K ho pref tight c nine a; omega
  have range : k≤8:=by omega
  have p0:=positivePure K ho pref c (by change 0<k; omega)
  have q0:=positivePure K ho pref (!c) (by change 0<k; omega)
  have parts:=partsCount K ho c
  change p+q+m+2=k at parts
  have orient : p≤q:=sort
  have table:=tables9 lo range p0 q0 orient parts
  obtain ⟨col,row⟩:=frontierDegree K c a b (by decide) e
  have rem:=applyTable K ho pref tight c table rfl a b rfl rfl rfl col row e
  have ctx : State K f S c k 9 9 p q m D:=⟨ho,pref,tight,rfl,a,b,rfl,rfl,rfl,rfl,col,row⟩
  change D∈rest9 k p q at rem
  unfold rest9 at rem
  split at rem
  · rename_i h; obtain ⟨kk,pp,qq⟩:=h
    have mm : m=0:=by omega
    rw [kk,pp,qq,mm] at ctx
    exact P11Close9K6P2Q2.closed ctx rem
  exact List.not_mem_nil rem
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.noWindow9
