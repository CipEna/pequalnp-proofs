import PEqualNP.Research.L_meta_8101.L_meta_8101_P11CoreGrid
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11TailWindows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11TripleContainment
namespace Cached8101.Cross
open SixCore (core)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 800000
def BlockedWindow (K : Candidate) (f : V→OperandId 20) (c : Bool) : Prop :=
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  let T:=tagged f c; let M:=tagged f (!c); let Y:=fringe K f (!c); let U:=fringe K f c
  let W:=(FreeRoute.crowded K f c 4).card; let H:=(FreeRoute.crowded K f c 7).card
  BlockedProfile K f c ∧
  ((paired f).card+2*W+H≤3*(freeFor K f c).card+edges T Y ∧
    A.card≤3*(pureSigns K f c).card+3*W+(A.card-6)*H+edges T Y+edges U Y) ∧
  (Density.coreFloor A.card B.card≤edges A B ∧ 14≤edges A B ∧ (19≤A.card+B.card → 15≤edges A B)) ∧
  ∀(R : ProfileRoute K f c) (F : FreeRoute K f c R),
    ((∑p∈T,((FreeRoute.firstHolders R p).erase p).card)+(∑p∈T,(F.spill p).card)≤edges A M ∧
      (edges A M≤∑p∈T,((FreeRoute.firstHolders R p).erase p).card → ∀p∈T,F.secondHolders p⊆FreeRoute.firstHolders R p)) ∧
    (∀p∈T,∀q∈T,p≠q → R.toPacking.label p=R.toPacking.label q → 3≤(FreeRoute.firstHolders R p).card →
      Disjoint (F.spill p) (F.spill q) ∧ (F.label p=F.label q → F.secondHolders p⊆FreeRoute.firstHolders R p)) ∧
    (∀φ : Nat→Nat,Monotone φ → (∑p∈T,φ (F.jointHolders p).card)≤∑m∈B,φ (degree A m)) ∧
    ∀t,(A.card,B.card,edges A B,t)∈Density.tailWindows → (∑p∈T,((F.jointHolders p).card-2))≤t

theorem blockedWindow (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (aa : 9≤(core K.A K.B c).card) (bb : 9≤(core K.A K.B (!c)).card) : BlockedWindow K f c:=by
  refine ⟨blockedProfile K ho pref c,FreeRoute.capacity K ho pref c,Density.global K ho pref tight c aa bb,?_⟩
  intro R F
  exact ⟨⟨F.spillBudget ho pref,F.saturationContains ho pref⟩,
    fun _ pt _ qt ne same three => ⟨F.tripleSpillsDisjoint ho pref pt qt ne same three,F.commonBackupContained ho pref pt qt ne same three⟩,
    F.jointMass ho pref,fun _ test => Density.jointTail K ho pref F test⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.blockedWindow
