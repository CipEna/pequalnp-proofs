import PEqualNP.Research.L_meta_8101.L_meta_8101_P14LocalPure
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Saturated
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] vertices near core pureSigns
set_option maxHeartbeats 1000000
theorem zeroMiss {T Y:Finset V} (zero:edges T Y=0) {q y:V} (qt:q∈T) (ym:y∈Y):q∉near y:=by
  intro adj
  have pos:0<degree T y:=Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨qt,adj⟩⟩
  have le:=Finset.single_le_sum (s:=Y) (f:=degree T) (fun _ _=>Nat.zero_le _) ym
  change _≤edges T Y at le;omega

abbrev CleanRoute (K:Candidate) (f:V→OperandId 20) (c:Bool) (R:ProfileRoute K f c):=
  LocalPureRoute K f c R (fun _=>∅)

theorem cleanExists (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {c} (R:ProfileRoute K f c) (mix:(mixed K f c).card=0): Nonempty (CleanRoute K f c R):=by
  apply localPureEscape K ho pref R (fun _=>∅) (fun _ _=>Finset.empty_subset _)
  intro p _ s sm;rw [Finset.card_eq_zero.mp mix] at sm;exact (Finset.notMem_empty _ sm).elim

noncomputable def cleanPacking (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (G:CleanRoute K f c R) (no:edges (tagged f c) (fringe K f (!c))=0):
    Packing (tagged f c) (tagged f (!c)) (pureSigns K f c) where
  label:=G.lab
  mate:=R.toPacking.mate
  labels p pt:=G.pure p (taggedInCore ho pref c pt)
  mates:=R.toPacking.mates
  unique:=R.toPacking.unique
  cross p pt q qt eq ne:=by
    have qc:=taggedInCore ho pref c qt
    apply G.route p pt q _ _ ne
    · apply Finset.mem_sdiff.mpr;refine ⟨qc,?_⟩;intro saw
      obtain ⟨y,ym,hit⟩:=Finset.mem_biUnion.mp saw
      rw [Finset.empty_union] at ym
      exact zeroMiss no qt (Finset.mem_filter.mp ym).1 hit
    · change q∈vertices K.A K.B (G.lab p);rw [eq];exact G.holds q qc

/-- An untouched fringe client of a pure label forces one of that label's
tagged clients to hold the sign owned by the unique opposite fringe vertex. -/
theorem fringeOwnerHit (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (mix:(mixed K f c).card=0)
    {u} (single:fringe K f (!c)={u}) (someY:(fringe K f c).Nonempty)
    (tagMiss:edges (tagged f c) (fringe K f (!c))=0)
    (frMiss:edges (fringe K f c) (tagged f (!c))=0):
    ∃r∈tagged f c,r∈vertices K.A K.B (f u):=by
  classical
  obtain ⟨y,ym⟩:=someY
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨G⟩:=cleanExists K ho pref R mix
  let W:=cleanPacking K ho pref G tagMiss
  have yg:=G.pure y (Finset.mem_sdiff.mp ym).1
  have count:=((W.eightThree ((taggedCount ho c).trans k) p).2 _ yg)
  obtain ⟨r,rg⟩:=Finset.card_pos.mp (show 0<(W.group (G.lab y)).card from lt_of_lt_of_le (by decide : 0<2) count)
  obtain ⟨rt,rl⟩:=Finset.mem_filter.mp rg
  refine ⟨r,rt,?_⟩
  by_contra avoid
  have clear:heldFringe K f c r=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a am
    obtain ⟨af,hit⟩:=Finset.mem_filter.mp am
    rw [single,Finset.mem_singleton] at af
    exact avoid (af ▸ hit)
  have yc:y∈clearOf (core K.A K.B c) (∅∪heldFringe K f c r):=by
    rw [clear];simpa only [clearOf,Finset.empty_union,Finset.biUnion_empty,Finset.sdiff_empty] using (Finset.mem_sdiff.mp ym).1
  have hold:=G.holds y (Finset.mem_sdiff.mp ym).1
  change G.lab r=G.lab y at rl
  have hit:=G.route r rt y yc (by change y∈vertices K.A K.B (G.lab r);rw [rl];exact hold) (fun eq=>(Finset.mem_sdiff.mp ym).2 (eq ▸ rt))
  exact zeroMiss frMiss ym (R.toPacking.mates r rt) hit
end Cached8101.Cross
#print axioms Cached8101.Cross.fringeOwnerHit
