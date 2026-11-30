import PEqualNP.Research.L_meta_8101.L_meta_8101_P22DegreeSplit
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
attribute [local irreducible] core near pureSigns vertices
set_option maxHeartbeats 1200000

/-- The mate map is injective; a holder can omit its own mate only if it
is one of the tagged vertices on the source shore. -/
theorem localizedHolder {K f c q} (R:ProfileRoute K f c) {Z:Finset V}
    (inside:Z⊆tagged f c)
    (sees:∀p∈Z,q≠p → q∈near (R.toPacking.mate p)):
    Z.card≤degree (tagged f (!c)) q+(if q∈tagged f c then 1 else 0):=by
  classical
  let A:=Z.erase q
  have hit:A.image R.toPacking.mate⊆(tagged f (!c)).filter fun y=>y∈near q:=by
    intro y ym
    obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
    obtain ⟨ne,pz⟩:=Finset.mem_erase.mp pm
    exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (inside pz),
      near_mem.mpr (near_mem.mp (sees p pz ne.symm)).symm⟩
  have bound: A.card≤degree (tagged f (!c)) q:=by
    have card:=Finset.card_le_card hit
    rwa [Finset.card_image_of_injOn (fun p pm j jm eq=>
      R.toPacking.unique (inside (Finset.mem_erase.mp pm).2) (inside (Finset.mem_erase.mp jm).2) eq)] at card
  by_cases self:q∈Z
  · rw [if_pos (inside self)]
    have h:=Finset.card_erase_add_one self
    change (Z.erase q).card≤_ at bound;omega
  · have same:A=Z:=Finset.erase_eq_of_notMem self
    rw [same] at bound;omega

/-- Low tagged-neighbor degree forces a pure sign that can host the vertex:
all of its primary clients, and on a clear class all of its backup clients,
require distinct tagged mates except for the possible source vertex. -/
theorem lowPureCover {K f c} (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (T:Finset V) (clean:Bool) (d allowance:Nat)
    (inside:T⊆core K.A K.B c)
    (tax:∀q∈T,(if q∈tagged f c then 1 else 0)≤allowance)
    (clear:clean=true → T⊆clearOf (core K.A K.B c) (fringe K f (!c))):
    (T.filter (fun q=>degree (tagged f (!c)) q≤d)).card≤
      ∑s∈pureSigns K f c,if (if clean then max (R.n s) (F.t s) else R.n s)≤d+allowance
        then (T∩vertices K.A K.B s).card else 0:=by
  classical
  let C (s:OperandId 20):Finset V:=if (if clean then max (R.n s) (F.t s) else R.n s)≤d+allowance
    then T∩vertices K.A K.B s else ∅
  have sub:T.filter (fun q=>degree (tagged f (!c)) q≤d)⊆(pureSigns K f c).biUnion C:=by
    intro q qm;obtain ⟨qt,deg⟩:=Finset.mem_filter.mp qm
    obtain ⟨s,sp,_,held⟩:=corePureSign K ho (inside qt)
    have qv:q∈vertices K.A K.B s:=(Finset.mem_inter.mp held).1
    have pdeg:=localizedHolder (q:=q) R (Z:=R.toPacking.group s) (Finset.filter_subset ..) (by
      intro p pg ne;obtain ⟨pt,lab⟩:=Finset.mem_filter.mp pg
      exact R.localize p pt q (lab.symm ▸ held) ne)
    change R.n s≤_ at pdeg
    have a:=tax q qt
    have ok:(if clean then max (R.n s) (F.t s) else R.n s)≤d+allowance:=by
      cases clean with
      | false=>simp only [Bool.false_eq_true,ite_false];omega
      | true=>
        have fdeg:=localizedHolder (q:=q) R (Z:=F.group s) (Finset.filter_subset ..) (by
          intro p pg ne;obtain ⟨pt,lab⟩:=Finset.mem_filter.mp pg
          exact F.clear p pt q (clear rfl qt) (by change q∈vertices K.A K.B (F.label p);rwa [lab]) ne)
        change F.t s≤_ at fdeg
        simp only [ite_true,max_le_iff];constructor <;> omega
    exact Finset.mem_biUnion.mpr ⟨s,sp,by simpa only [C,if_pos ok] using Finset.mem_inter.mpr ⟨qt,qv⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum;intro s _
  by_cases ok:(if clean then max (R.n s) (F.t s) else R.n s)≤d+allowance
  · simp only [C,if_pos ok,le_refl]
  · simp only [C,if_neg ok,Finset.card_empty,le_refl]
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.lowPureCover
