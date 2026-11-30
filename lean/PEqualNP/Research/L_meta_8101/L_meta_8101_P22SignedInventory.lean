import PEqualNP.Research.L_meta_8101.L_meta_8101_P21QualifiedHigh
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21OneSeven
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22SixWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EightTwo
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22TenSingle
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Single9X11K7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22ClearFringeCover
namespace Cached8101.Cross.BlockBudget.Front21.P22SignedInventory
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000
def extra (K:Candidate) (f:V→OperandId 20):Prop:=∀c,(core K.A K.B c).card=9 →
  edges (core K.A K.B c) (core K.A K.B (!c))=16 →
  ((core K.A K.B (!c)).card=10 → 2≤(pureSigns K f c).card) ∧
  ((core K.A K.B (!c)).card=11 →
    (((paired f).card=7 → 2≤(pureSigns K f c).card) ∧
    ((paired f).card=8 → ((pureSigns K f c).card,(pureSigns K f (!c)).card)=(2,3))))
theorem refined {K f S} (o:∀v,Owns K.A K.B v (f v)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S):extra K f:=by
  intro c a e;constructor
  · intro b
    have bot:=allAtLeastSix K o p
    have hi:=tenAtMostSeven o p t a b e
    rcases (show ∀n:Nat,6≤n → n≤7 → n=6 ∨ n=7 from by intro n l h;omega) _ bot hi with k|k
    · exact P22TenSingle.needsTwo o p t k a b e
    · exact sevenNeedsTwo o p t k a b e
  · intro b;constructor
    · intro k;exact P22Single9X11K7.needsTwo o p t k a b e
    · intro k
      have opt:=P21FamiliesFinalCompanion.prove9x11 o p t c a b e
      rw [k] at opt
      have cases:∀w∈P21FamiliesFinalCompanion.KShape9X11K8.leftOver,w=(2,2) ∨ w=(2,3):=by decide +kernel
      rcases cases _ opt with h|h
      · exact (P22EightTwo.excluded o p t k a b e (congrArg Prod.fst h) (congrArg Prod.snd h)).elim
      · exact h
def lowClass (K:Candidate) (f:V→OperandId 20):Prop:=∀c (R:ProfileRoute K f c) (F:FreeRoute K f c R) (d:Nat),
  ((clearOf (fringe K f c) (fringe K f (!c))).filter (fun q=>degree (tagged f (!c)) q≤d)).card≤
    ∑s∈pureSigns K f c,if max (R.n s) (F.t s)≤d then FreeRoute.b K f c s else 0
def tenPairs : Nat → List (Nat×Nat)
  | 6=>[(2,2)]
  | 7=>[(2,2),(2,3)]
  | _=>[]
def elevenPairs : Nat → List (Nat×Nat)
  | 7=>[(2,2),(2,3)]
  | 8=>[(2,3)]
  | _=>[]

theorem tenInventory {K f S c} (o:∀v,Owns K.A K.B v (f v)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9)
    (b:(core K.A K.B (!c)).card=10) (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):
    ((pureSigns K f c).card,(pureSigns K f (!c)).card)∈tenPairs (paired f).card:=by
  have lo:=(refined o p t c a e).1 b
  have old:=P21FamiliesTenOnly.prove9x10 o p t c a b e
  have bot:=allAtLeastSix K o p;have top:=tenAtMostSeven o p t a b e
  rcases (show ∀n:Nat,6≤n → n≤7 → n=6 ∨ n=7 from by intro n l h;omega) _ bot top with k|k
  · rw [k] at old ⊢
    exact (by decide +kernel : ∀x∈P21FamiliesTenOnly.KShape9X10K6.leftOver,2≤x.1 → x∈tenPairs 6) _ old lo
  · rw [k] at old ⊢
    exact (by decide +kernel : ∀x∈P21FamiliesTenOnly.KShape9X10K7.leftOver,2≤x.1 → x∈tenPairs 7) _ old lo
theorem elevenInventory {K f S c} (o:∀v,Owns K.A K.B v (f v)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9)
    (b:(core K.A K.B (!c)).card=11) (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):
    ((pureSigns K f c).card,(pureSigns K f (!c)).card)∈elevenPairs (paired f).card:=by
  have data:=(refined o p t c a e).2 b
  rcases actualSixWindow o p t c a b e with k|k
  · have old:=P21FamiliesFinalCompanion.prove9x11 o p t c a b e
    rw [k] at old ⊢
    exact (by decide +kernel : ∀x∈P21FamiliesFinalCompanion.KShape9X11K7.leftOver,2≤x.1 → x∈elevenPairs 7) _ old (data.1 k)
  · rw [k,data.2 k];decide +kernel
theorem familyCount:
    ((List.range 11).map (fun k=>(tenPairs k).length+(elevenPairs k).length+
      (P21FamiliesFinalCompanion.win10x10 k).length)).sum=17:=by decide +kernel
end Cached8101.Cross.BlockBudget.Front21.P22SignedInventory
#print axioms Cached8101.Cross.BlockBudget.Front21.P22SignedInventory.refined
#print axioms Cached8101.Cross.BlockBudget.Front21.P22SignedInventory.tenInventory
#print axioms Cached8101.Cross.BlockBudget.Front21.P22SignedInventory.elevenInventory
#print axioms Cached8101.Cross.BlockBudget.Front21.P22SignedInventory.familyCount
