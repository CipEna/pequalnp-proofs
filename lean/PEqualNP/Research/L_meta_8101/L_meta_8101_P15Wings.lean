import PEqualNP.Research.L_meta_8101.L_meta_8101_P8SixSparse
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 600000
structure Wing (T U Y:Finset V) (m:V→V) where
  tips:Finset V
  inside:tips⊆T
  two:tips.card=2
  center:V
  centerIn:center∈T
  centerOut:center∉tips
  tipsClear:∀p∈tips,p∉Y.biUnion near
  centerClear:center∉Y.biUnion near
  dirt:∀p∈tips,∃u∈U,u∈near (m p)
  switch:∀p∈tips,∀q∈tips,q≠p → q∈near (m p)
  star:∀p∈T,p∉tips → p≠center → center∈near (m p)

namespace Wing
theorem dirtyMate {T U Y m} (W:Wing T U Y m) {p} (pt:p∈W.tips):m p∈U.biUnion near:=by
  obtain ⟨u,um,edge⟩:=W.dirt p pt
  exact Finset.mem_biUnion.mpr ⟨u,um,near_mem.mpr (near_mem.mp edge).symm⟩

theorem four {T M U Y m n} (W:Wing T U Y m) (B:Wing M Y U n)
    (hit:∀v∈T,m v∈M) (inv:∀v∈T,n (m v)=v):4≤edges (M \ B.tips) W.tips:=by
  classical
  have low (p) (pm:p∈W.tips):2≤degree (M \ B.tips) p:=by
    have t:=W.inside pm
    have dirty:=W.dirtyMate pm
    have out:m p∉B.tips:=fun q=>B.tipsClear _ q dirty
    have diff:m p≠B.center:=fun eq=>B.centerClear (eq ▸ dirty)
    have centerHit:=B.star (m p) (hit p t) out diff
    rw [inv p t] at centerHit
    have nn:0<(W.tips.erase p).card:=by have eq:=Finset.card_erase_add_one pm;rw [W.two] at eq;omega
    obtain ⟨q,qm⟩:=Finset.card_pos.mp nn
    obtain ⟨qp,qin⟩:=Finset.mem_erase.mp qm
    have qdirty:=W.dirtyMate qin
    have adj:=W.switch q qin p pm (Ne.symm qp)
    have qout:m q∉B.tips:=fun h=>B.tipsClear _ h qdirty
    have distinct:B.center≠m q:=fun eq=>B.centerClear (eq.symm ▸ qdirty)
    have inc:({B.center,m q}:Finset V)⊆(M \ B.tips).filter (fun x=>x∈near p):=by
      intro v vm; rcases Finset.mem_insert.mp vm with rfl|one
      · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨B.centerIn,B.centerOut⟩,centerHit⟩
      · obtain rfl:=Finset.mem_singleton.mp one
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hit _ (W.inside qin),qout⟩,near_mem.mpr (near_mem.mp adj).symm⟩
    have ret:=Finset.card_le_card inc; rw [Finset.card_pair distinct] at ret;exact ret
  have lower:=Finset.sum_le_sum low
  rw [Finset.sum_const,smul_eq_mul,W.two] at lower;exact lower

theorem eight {T M U Y m n} (W:Wing T U Y m) (B:Wing M Y U n)
    (hit:∀v∈T,m v∈M) (inv:∀v∈T,n (m v)=v) (hit':∀v∈M,n v∈T) (inv':∀v∈M,m (n v)=v):
    8≤edges T M:=by
  have l:=W.four B hit inv;have r:=B.four W hit' inv'
  have s:=splitShore W.inside M
  have cap:=edgesMono (Finset.sdiff_subset : M \ B.tips⊆M) (Finset.Subset.refl W.tips)
  rw [symmetric M W.tips] at cap
  have rc:=edgesMono (Finset.Subset.refl (T \ W.tips)) B.inside
  omega
end Wing
end Cached8101.Cross
#print axioms Cached8101.Cross.Wing.eight
