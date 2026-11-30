import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenOnly
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenNo2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenNo3
namespace Cached8101.Cross.BlockBudget.Front21.P23ElevenBeyondSixteen
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired pureSigns
def constraint (K:Candidate):Prop:=∀c,(core K.A K.B c).card=9 → (core K.A K.B (!c)).card=11 →
    edges (core K.A K.B c) (core K.A K.B (!c))≠16
theorem excluded {K f S} (o:∀v,Owns K.A K.B v (f v)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S):constraint K:=by
  intro c a b e
  obtain ⟨k,h⟩:=P23SevenOnly.seven o p t c a b e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · exact P23SevenNo2.excluded o p t k a b e (congrArg Prod.fst h) (congrArg Prod.snd h)
  · exact P23SevenNo3.excluded o p t k a b e (congrArg Prod.fst h) (congrArg Prod.snd h)
theorem remainingFamilyCount:
    ((List.range 11).map (fun k=>(P22SignedInventory.tenPairs k).length+(P21FamiliesFinalCompanion.win10x10 k).length)).sum=14:=by decide +kernel
end Cached8101.Cross.BlockBudget.Front21.P23ElevenBeyondSixteen
#print axioms Cached8101.Cross.BlockBudget.Front21.P23ElevenBeyondSixteen.excluded
#print axioms Cached8101.Cross.BlockBudget.Front21.P23ElevenBeyondSixteen.remainingFamilyCount
