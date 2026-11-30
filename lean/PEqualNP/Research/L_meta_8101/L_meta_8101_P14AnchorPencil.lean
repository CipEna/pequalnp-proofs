import PEqualNP.Research.L_meta_8101.L_meta_8101_P14AnchoredShore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Wire
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near pureSigns vertices
set_option maxHeartbeats 1200000

theorem fringeClearSize {K:Candidate} {f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=7) (aa:(core K.A K.B c).card=10) (w:0<(actual K f c).w) (H:Finset V):
    ((clearOf (core K.A K.B c) (H∪fringe K f (!c)))\tagged f c).card≤2:=by
  classical
  let U:=fringe K f c;let Y:=fringe K f (!c)
  have es:0<(incidenceSet U Y).card:=by rw [incidenceCount];exact w
  obtain ⟨⟨u,y⟩,he⟩:=Finset.card_pos.mp es
  obtain ⟨um,ym,uy⟩:=memInc.mp he
  have sz:U.card=3:=by
    change (core K.A K.B c \ tagged f c).card=3
    rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),aa,taggedCount ho,k]
  have miss:=Finset.card_erase_add_one um
  apply (Finset.card_le_card (t:=U.erase u) _).trans (show (U.erase u).card≤2 by omega)
  intro p pm;obtain ⟨pc,pt⟩:=Finset.mem_sdiff.mp pm;obtain ⟨pa,cl⟩:=Finset.mem_sdiff.mp pc
  exact Finset.mem_erase.mpr ⟨fun eq=>cl (Finset.mem_biUnion.mpr ⟨y,Finset.mem_union_right _ ym,eq ▸ uy⟩),
    Finset.mem_sdiff.mpr ⟨pa,pt⟩⟩

/-- Each opposite holder of the unique mixed sign costs distinct incidences
into the same clear set. No assumption of incidence with its partner. -/
theorem anchorPencil {K:Candidate} {f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=7) (aa:(core K.A K.B c).card=10) (bb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (two:(pureSigns K f c).card=2)
    (w:0<(actual K f c).w) {i y} (one:mixed K f c={i}) (yc:color y=(!c)) (hit:y∈vertices K.A K.B i):
    7≤(actual K f c).y+(actual K f c).w+degree (clearOf (core K.A K.B c) (fringe K f (!c))) y:=by
  classical
  let A:=core K.A K.B c;let Y:=fringe K f (!c);let W:=clearOf A Y
  obtain ⟨R⟩:=getProfile K ho pref c
  have hhit:∀p∈tagged f c,∀s∈mixed K f c,p∈vertices K.A K.B s → ∃u∈({y}:Finset V),u∈vertices K.A K.B s:=by
    intro p pt s sm _
    obtain rfl:=Finset.mem_singleton.mp (one ▸ sm)
    exact ⟨y,Finset.mem_singleton_self _,hit⟩
  obtain ⟨G⟩:=anchorRoute K ho pref R (fun _=>{y}) (fun _ _=>Finset.singleton_subset_iff.mpr (mem_sameColor.mpr yc)) hhit
  have small:=anchorCount ho pref G two k aa bb e (fringeClearSize ho pref k aa w {y})
  have rem:clearOf A (({y}:Finset V)∪Y)=W\near y:=by ext p;simp [clearOf,W,Finset.mem_biUnion,and_assoc,and_left_comm,and_comm]
  change (clearOf A (({y}:Finset V)∪Y)).card≤3 at small
  rw [rem] at small
  have split:=Finset.card_sdiff_add_card_inter W (near y)
  have eq:W∩near y=W.filter (fun q=>q∈near y):=by ext p;simp
  rw [eq] at split
  change (W\near y).card+degree W y=W.card at split
  have lost:=missedCost A Y
  have fr:(actual K f c).w+(actual K f c).y=edges A Y:=splitShore (taggedInCore ho pref c) _
  change A.card≤W.card+edges A Y at lost
  change A.card=10 at aa
  change 7≤_+_+degree W y
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.anchorPencil
