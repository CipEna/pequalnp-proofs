import PEqualNP.Research.L_meta_8101.L_meta_8101_P20OwnerBackups
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core coreMem)
open ProfileRoute (h v)
open FreeRoute (G B g)
attribute [local irreducible] vertices near pureSigns
set_option maxHeartbeats 1200000

/-- A single eligible free backup prices any opposite holder by all its clear tagged centers.
The same bound applies at any core sizes and with any number of opposite fringe vertices. -/
theorem singletonPrice {K f c q y s} (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f) (qu:q∈fringe K f c) (yt:y∈tagged f (!c))
    (hit:y∈vertices K.A K.B (f q))
    (unique:∀i∈eligible K f c q,y∉vertices K.A K.B i → i=s):
    h K f c s≤degree (tagged f c) y+(actual K f c).y:=by
  classical
  let T:=tagged f c
  let price:=g K f c s
  have opp:∀u∈({y}:Finset V),color u≠c:=by
    intro u um;obtain rfl:=Finset.mem_singleton.mp um
    exact fun z=>negFlip c ((mem_sameColor.mp (Finset.mem_filter.mp yt).1).symm.trans z)
  have bound:=Owner19.weightedBackupCost (c:=c) (A:={y}) (U:=T) (T:=T) ho pref opp
    (Finset.Subset.refl _) (fun _=>price) (by
      intro u um _;obtain rfl:=Finset.mem_singleton.mp um
      refine ⟨q,qu,hit,?_⟩
      intro i free held ds
      have elig:i∈eligible K f c q:=Finset.mem_filter.mpr
        ⟨free,held,ds.mono_right (Finset.subset_insert _ _)⟩
      have same:=unique i elig (fun h=>Finset.disjoint_left.mp ds h (Finset.mem_insert_self ..))
      subst i;apply Finset.card_le_card
      intro p pm
      have pt:p∈T:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp pm).1).1
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨fun e=>(Finset.mem_sdiff.mp qu).2 (e ▸ pt),
        Finset.mem_union_left _ pm⟩,pt⟩)
  rw [Finset.sum_singleton,symmetric ({y}:Finset V) T] at bound
  have priceBound:price≤degree T y:=by
    have z:edges T {y}=degree T y:=by simp [edges]
    rw [z] at bound;omega
  have clear: h K f c s≤price+(actual K f c).y:=(FreeRoute.clearBounds K f c s).2.2.1
  exact clear.trans (Nat.add_le_add_right priceBound _)
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.singletonPrice
