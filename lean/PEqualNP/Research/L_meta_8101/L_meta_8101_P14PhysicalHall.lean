import PEqualNP.Research.L_meta_8101.L_meta_8101_P14LocalPure
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 900000

/-- Test a proposed partner against every permissible family of blockers. Each
family may choose a different pure signed operand, but the partner is fixed. -/
def CanMate (K:Candidate) (f:V→OperandId 20) (c:Bool) (p y:V):Prop:=
  ∀H:V→Finset V,(∀r∈tagged f c,H r⊆sameColor (!c)) →
  (∀r∈tagged f c,∀s∈mixed K f c,r∈vertices K.A K.B s → ∃l∈H r,l∈vertices K.A K.B s) →
  ∃s∈pureSigns K f c,p∈vertices K.A K.B s ∧
    ∀q∈clearOf (core K.A K.B c) (H p ∪ heldFringe K f c p),
      q∈vertices K.A K.B s → q≠p → q∈near y

theorem canMatePartner (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (R:ProfileRoute K f c) {p} (pt:p∈tagged f c):
    CanMate K f c p (R.toPacking.mate p):=by
  intro H opp hit
  obtain ⟨G⟩:=localPureEscape K ho pref R H opp hit
  have pc:=taggedInCore ho pref c pt
  exact ⟨G.lab p,G.pure p pc,G.holds p pc,G.route p pt⟩

noncomputable def partnerOptions (K:Candidate) (f:V→OperandId 20) (c:Bool) (p:V):Finset V:=by
  classical exact (tagged f (!c)).filter fun y=>CanMate K f c p y ∧ CanMate K f (!c) y p

/-- For any subset of one shore's tags, the union of partners that pass the
physical-operand tests in both directions must have at least that size. -/
theorem physicalHall (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (c:Bool) {X:Finset V} (sub:X⊆tagged f c):
    X.card≤(X.biUnion (partnerOptions K f c)).card:=by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨L⟩:=getProfile K ho pref (!c)
  have opt {p} (pt:p∈tagged f c):R.toPacking.mate p∈partnerOptions K f c p:=by
    let y:=R.toPacking.mate p
    have yt:y∈tagged f (!c):=R.toPacking.mates p pt
    have bt:=L.toPacking.mates y yt
    have bc:=mem_sameColor.mp (Finset.mem_filter.mp bt).1
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have eq:L.toPacking.mate y=p:=sameOwnerInjective ho (by simpa only [Bool.not_not,pc] using bc)
      ((L.same y yt).trans (R.same p pt))
    apply Finset.mem_filter.mpr;refine ⟨yt,canMatePartner K ho pref R pt,?_⟩
    have pass:=canMatePartner K ho pref L yt
    rw [eq] at pass
    exact pass
  have incl:X.image R.toPacking.mate⊆X.biUnion (partnerOptions K f c):=by
    intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
    exact Finset.mem_biUnion.mpr ⟨p,pm,opt (sub pm)⟩
  have cap:=Finset.card_le_card incl
  rwa [Finset.card_image_of_injOn (fun _ hx _ hy eq=>R.toPacking.unique (sub hx) (sub hy) eq)] at cap
end Cached8101.Cross
#print axioms Cached8101.Cross.physicalHall

