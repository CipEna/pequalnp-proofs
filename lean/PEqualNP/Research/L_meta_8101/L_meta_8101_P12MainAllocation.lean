import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Applied
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deposit8A9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Case8P2Z10X2Y2W1N1M5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Case8P2Z10X2Y2W1N2M1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ClashCuts
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] near vertices core pureSigns
set_option maxHeartbeats 1200000
abbrev central : Caps:=⟨10,2,2,1⟩
theorem centralOne {K f S c} (C:State K f S c 8 10 10 2 2 2 central)
    (cost:edges (core K.A K.B c) (core K.A K.B (!c))=15) (cnt:(activeMix K f c).card≤1) : False:=by
  apply byFour C cost Deposit8A9.checked (Deposit8A9.mono (10:Fin 16) (3:Fin 7)) (by decide)
    (actualFive K f c) cnt (by decide) (oneSound G8M5Y2.single (by decide : 1≤1))
    Case8P2Z10X2Y2W1N1M5.tested
theorem noCentralTwo {K f S c} (C:State K f S c 8 10 10 2 2 2 central)
    (cost:edges (core K.A K.B c) (core K.A K.B (!c))=15) : False:=by
  rcases actualModesTwo K C.owns C.prefers C.tight c C.mixedSize with low|low|both
  · exact centralOne C cost low
  · exact centralOne C.flip (by simpa only [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c)] using cost) low
  · have cap:(activeMix K f c).card≤2:=(Finset.card_le_card (Finset.filter_subset _ _)).trans C.mixedSize.le
    exact byFour C cost Deposit8A9.checked (Deposit8A9.mono (10:Fin 16) (3:Fin 7)) (by decide)
      both cap (by decide) (twoSound G8M1Y2.single G8M1Y2.double) Case8P2Z10X2Y2W1N2M1.tested

theorem squareEightSorted (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {S} (tight:Matching.TightSet K (paired f).card S) (c:Bool) (k:(paired f).card=8)
    (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (sort:(pureSigns K f c).card≤(pureSigns K f (!c)).card) :
    (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧ actual K f c≠central:=by
  have prs:=twoOnLargeCore K ho pref tight c a.ge (show 7≤(paired f).card by omega)
  have parts:=partsCount K ho c
  have remain:=square15Coarse K ho pref tight c a b e sort
  rw [k] at remain
  let p:=(pureSigns K f c).card; let q:=(pureSigns K f (!c)).card
  change actual K f c∈twelveRest 8 p q at remain
  by_cases pp:p=2 ∧ q=2
  · obtain ⟨pa,pb⟩:=pp
    refine ⟨pa,pb,?_⟩
    intro alloc
    obtain ⟨col,row⟩:=square15Degrees K c a b e
    change (pureSigns K f c).card=2 at pa; change (pureSigns K f (!c)).card=2 at pb
    exact noCentralTwo ⟨ho,pref,tight,k,a,b,pa,pb,by omega,alloc,fun i im=>(col i im).trans (by decide),fun i im=>(row i im).trans (by decide)⟩ e
  by_cases pq:p=3 ∧ q=3
  · obtain ⟨pa,pb⟩:=pq
    simp only [pa,pb] at remain
    change actual K f c∈[⟨10,2,2,1⟩,⟨11,1,1,2⟩] at remain
    have no:=eightThreeCuts K ho pref c k pa pb
    simpa [no.1,no.2] using remain
  have empty:twelveRest 8 p q=[]:=by simp [twelveRest,pp,pq]
  exact False.elim (List.not_mem_nil (empty ▸ remain))
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.squareEightSorted
